-- Prove2me | solution 1 for P06_AND_tree_IPS_exact_strahler
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T23:11:48.391671+00:00
-- url     : https://prove2.me/submissions/ecf14c01-317a-46b7-8885-3645c105777e

import Definitions.hex_c7.hex_c5.Def_P06AndTreeStrahler
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.Finsupp.Weight

namespace AndTreeIPS
variable {R : Type} [CommRing R]

theorem branch_polynomial_identity (a b y : R) :
    a * b * (1 - y) + ((1 - a) - y * (1 - a)) +
      a * ((1 - b) - y * (1 - b)) = 1 - y := by
  ring

theorem branch_polynomial_identity_swapped (a b y : R) :
    a * b * (1 - y) + ((1 - b) - y * (1 - b)) +
      b * ((1 - a) - y * (1 - a)) = 1 - y := by
  ring

end AndTreeIPS


-- Source module: Upper

set_option autoImplicit false

namespace AndTreeIPS
open MvPolynomial


theorem strahler_pos (t : Tree) : 0 < strahler t := by
  induction t with
  | leaf => simp [strahler]
  | branch l r ihl ihr =>
      simp only [strahler]
      split <;> omega

theorem strahler_left_le_branch (l r : Tree) :
    strahler l ≤ strahler (.branch l r) := by
  simp only [strahler]
  split <;> omega

theorem strahler_right_le_branch (l r : Tree) :
    strahler r ≤ strahler (.branch l r) := by
  simp only [strahler]
  split <;> omega

theorem strahler_branch_eq_of_eq (l r : Tree) (h : strahler l = strahler r) :
    strahler (.branch l r) = strahler l + 1 := by
  simp [strahler, h]

theorem strahler_branch_eq_of_ne (l r : Tree) (h : strahler l ≠ strahler r) :
    strahler (.branch l r) = max (strahler l) (strahler r) := by
  simp [strahler, h]
variable {R : Type} [CommRing R]

noncomputable def leafCertificate : MvPolynomial SourceIndex R :=
  MvPolynomial.X (Sum.inr Port.root) + MvPolynomial.X (Sum.inr (Port.leaf []))

theorem leaf_certificate_valid :
    isCertificate (R := R) Tree.leaf (leafCertificate (R := R)) := by
  constructor
  · simp [leafCertificate, sourceZero, eval₂_X]
  · simp [leafCertificate, sourceGenerators, generator, subtree, eval₂_X]

end AndTreeIPS


-- Source module: Lower

set_option autoImplicit false

namespace AndTreeIPS

open MvPolynomial

variable {R : Type} [Field R]

/-- Every IPS certificate is nonconstant, independently of the shape of the tree. -/
theorem certificate_degree_pos (t : Tree) (c : MvPolynomial SourceIndex R)
    (hc : isCertificate t c) : 0 < c.totalDegree := by
  by_contra h
  have hdeg : c.totalDegree = 0 := Nat.eq_zero_of_not_pos h
  have hconst : c = C (c.coeff 0) := (totalDegree_eq_zero_iff_eq_C).mp hdeg
  rcases hc with ⟨hzero, hone⟩
  rw [hconst, eval₂_C] at hzero hone
  rw [hzero] at hone
  exact (zero_ne_one : (0 : MvPolynomial Address R) ≠ 1) hone

theorem leaf_certificate_lower (R : Type) [Field R]
    (c : MvPolynomial SourceIndex R) (hc : isCertificate Tree.leaf c) :
    strahler Tree.leaf ≤ c.totalDegree := by
  simpa [strahler, Nat.succ_le_iff] using certificate_degree_pos (R := R) Tree.leaf c hc

end AndTreeIPS


-- Source module: UpperGeneral

set_option autoImplicit false

namespace AndTreeIPS

open MvPolynomial

variable {R : Type} [CommRing R]

/-- Looking below an address and then continuing along a path is the same as
looking below the concatenated address. -/
theorem subtree_append (t : Tree) (p q : Address) :
    subtree t (p ++ q) = (subtree t p).bind (fun s => subtree s q) := by
  induction p generalizing t with
  | nil => simp [subtree]
  | cons b p ih =>
      cases t with
      | leaf => cases b <;> rfl
      | branch l r => cases b <;> simpa [subtree, ih]

/-- Any successfully addressed descendant has no larger Strahler number than
its parent tree. -/
theorem strahler_subtree_le (t : Tree) (p : Address) (s : Tree)
    (h : subtree t p = some s) : strahler s ≤ strahler t := by
  induction p generalizing t s with
  | nil => simp [subtree] at h; subst s; exact le_rfl
  | cons b p ih =>
      cases t with
      | leaf => simp [subtree] at h
      | branch l r =>
          cases b with
          | false =>
              exact (ih l s (by simpa [subtree] using h)).trans
                (strahler_left_le_branch l r)
          | true =>
              exact (ih r s (by simpa [subtree] using h)).trans
                (strahler_right_le_branch l r)

theorem subtree_prefix_child (l r : Tree) (side : Bool) (p : Address) :
    subtree (.branch l r) (side :: p) = subtree (if side then r else l) p := by
  cases side <;> rfl

theorem strahler_branch_cost (l r : Tree) :
    strahler (.branch l r) =
      max (strahler l) (strahler r) +
        if strahler l = strahler r then 1 else 0 := by
  by_cases h : strahler l = strahler r <;> simp [strahler, h]

private def prefixAddress (side : Bool) (p : Address) : Address := side :: p

def embedPort (side : Bool) : Port → SourceIndex
  | .root => .inr .root
  | .leaf p => .inr (.leaf (side :: p))
  | .forward p => .inr (.forward (side :: p))
  | .left p => .inr (.left (side :: p))
  | .right p => .inr (.right (side :: p))
  | .boolean p => .inr (.boolean (side :: p))

def embedSource (side : Bool) : SourceIndex → SourceIndex
  | .inl p => .inl (side :: p)
  | .inr q => embedPort side q

/-- Rename a child's source variables into the corresponding addresses of its
parent tree.  The child's root-port variable is unused by `upperSource`. -/
noncomputable def liftChild (side : Bool)
    (p : MvPolynomial SourceIndex R) : MvPolynomial SourceIndex R :=
  MvPolynomial.rename (embedSource side) p

/-- A recursively constructed source polynomial evaluating to one minus the
input at the root. -/
noncomputable def upperSource : Tree → MvPolynomial SourceIndex R
  | .leaf => X (.inr (.leaf []))
  | .branch l r =>
      if strahler l ≥ strahler r then
        X (.inr (.forward [])) +
          (liftChild false (upperSource l) - X (.inr (.left []))) +
          X (.inl [false]) *
            (liftChild true (upperSource r) - X (.inr (.right [])))
      else
        X (.inr (.forward [])) +
          (liftChild true (upperSource r) - X (.inr (.right []))) +
          X (.inl [true]) *
            (liftChild false (upperSource l) - X (.inr (.left [])))

private def rootSourceIndex : SourceIndex := .inr Port.root

private theorem root_not_vars_add (p q : MvPolynomial SourceIndex R)
    (hp : rootSourceIndex ∉ p.vars) (hq : rootSourceIndex ∉ q.vars) :
    rootSourceIndex ∉ (p + q).vars := by
  intro h
  rcases Finset.mem_union.mp (Finset.mem_of_subset (vars_add_subset p q) h) with h | h
  · exact hp h
  · exact hq h

private theorem root_not_vars_sub (p q : MvPolynomial SourceIndex R)
    (hp : rootSourceIndex ∉ p.vars) (hq : rootSourceIndex ∉ q.vars) :
    rootSourceIndex ∉ (p - q).vars := by
  intro h
  have hsub : (p - q).vars ⊆ p.vars ∪ q.vars := by
    rw [sub_eq_add_neg]
    calc
      (p + -q).vars ⊆ p.vars ∪ (-q).vars := vars_add_subset p (-q)
      _ = p.vars ∪ q.vars := by rw [vars_neg]
  rcases Finset.mem_union.mp (Finset.mem_of_subset hsub h) with h | h
  · exact hp h
  · exact hq h

private theorem root_not_vars_mul (p q : MvPolynomial SourceIndex R)
    (hp : rootSourceIndex ∉ p.vars) (hq : rootSourceIndex ∉ q.vars) :
    rootSourceIndex ∉ (p * q).vars := by
  intro h
  rcases Finset.mem_union.mp (Finset.mem_of_subset (vars_mul p q) h) with h | h
  · exact hp h
  · exact hq h

theorem upperSource_root_not_mem_vars [Nontrivial R] (t : Tree) :
    rootSourceIndex ∉ (upperSource (R := R) t).vars := by
  induction t with
  | leaf => simp [upperSource, rootSourceIndex, vars_X]
  | branch l r ihl ihr =>
      have noX (i : SourceIndex) (hi : i ≠ rootSourceIndex) :
          rootSourceIndex ∉ (X i : MvPolynomial SourceIndex R).vars := by
        rw [vars_X]
        simpa [ne_comm] using hi
      have noLift (side : Bool) (t : Tree)
          (ht : rootSourceIndex ∉ (upperSource (R := R) t).vars) :
          rootSourceIndex ∉
            (liftChild (R := R) side (upperSource (R := R) t)).vars := by
        intro h
        obtain ⟨i, hi, heq⟩ := mem_vars_rename (embedSource side)
          (upperSource (R := R) t) h
        cases i with
        | inl p => exact False.elim (by simpa [rootSourceIndex, embedSource] using heq)
        | inr q =>
            cases q with
            | root => exact ht (by simpa [rootSourceIndex, embedSource, embedPort] using hi)
            | leaf p => simp [rootSourceIndex, embedSource, embedPort] at heq
            | forward p => simp [rootSourceIndex, embedSource, embedPort] at heq
            | left p => simp [rootSourceIndex, embedSource, embedPort] at heq
            | right p => simp [rootSourceIndex, embedSource, embedPort] at heq
            | boolean p => simp [rootSourceIndex, embedSource, embedPort] at heq
      simp only [upperSource]
      split
      · apply root_not_vars_add
        · apply root_not_vars_add
          · exact noX (.inr (.forward [])) (by decide)
          · exact root_not_vars_sub (liftChild false (upperSource l))
              (X (.inr (.left []))) (noLift false l ihl)
              (noX (.inr (.left [])) (by decide))
        · apply root_not_vars_mul
          · exact noX (.inl [false]) (by decide)
          · exact root_not_vars_sub (liftChild true (upperSource r))
              (X (.inr (.right []))) (noLift true r ihr)
              (noX (.inr (.right [])) (by decide))
      · apply root_not_vars_add
        · apply root_not_vars_add
          · exact noX (.inr (.forward [])) (by decide)
          · exact root_not_vars_sub (liftChild true (upperSource r))
              (X (.inr (.right []))) (noLift true r ihr)
              (noX (.inr (.right [])) (by decide))
        · apply root_not_vars_mul
          · exact noX (.inl [true]) (by decide)
          · exact root_not_vars_sub (liftChild false (upperSource l))
              (X (.inr (.left []))) (noLift false l ihl)
              (noX (.inr (.left [])) (by decide))

/-- The address embedding matches source-zero substitutions exactly. -/
theorem sourceZero_embed (side : Bool) (i : SourceIndex) :
    sourceZero (R := R) (embedSource side i) =
      MvPolynomial.rename (prefixAddress side) (sourceZero (R := R) i) := by
  cases i with
  | inl p => simp [sourceZero, embedSource, prefixAddress]
  | inr q => cases q <;> simp [sourceZero, embedSource, embedPort]

/-- Applying an address renaming after substitution is equivalent to renaming
the substituted source variables. -/
theorem eval₂_rename_output (f : Address → Address)
    (g : SourceIndex → MvPolynomial Address R) (p : MvPolynomial SourceIndex R) :
    eval₂ C (MvPolynomial.rename f ∘ g) p =
      MvPolynomial.rename f (eval₂ C g p) := by
  let k : MvPolynomial Address R →+* MvPolynomial Address R :=
    (MvPolynomial.rename f).toRingHom
  calc
    eval₂ C (k ∘ g) p =
        eval₂ k (k ∘ g) (MvPolynomial.map C p) := by
      have hk : k.comp C = C := by
        ext r
        simp [k]
      rw [MvPolynomial.eval₂_map, hk]
    _ = k (eval₂ C g p) := by
      simpa [k] using (MvPolynomial.eval₂_comp_right k C g p).symm

theorem eval_liftChild_sourceZero (side : Bool) (p : MvPolynomial SourceIndex R) :
    eval₂ C (sourceZero (R := R)) (liftChild side p) =
      MvPolynomial.rename (prefixAddress side)
        (eval₂ C (sourceZero (R := R)) p) := by
  rw [liftChild, MvPolynomial.eval₂_rename]
  have hcomp : sourceZero (R := R) ∘ embedSource side =
      MvPolynomial.rename (prefixAddress side) ∘ sourceZero (R := R) := by
    funext i
    exact sourceZero_embed side i
  rw [hcomp]
  exact eval₂_rename_output (R := R) (prefixAddress side) (sourceZero (R := R)) p

theorem upperSource_sourceZero (t : Tree) :
    eval₂ C (sourceZero (R := R)) (upperSource (R := R) t) = 0 := by
  induction t with
  | leaf => simp [upperSource, sourceZero]
  | branch l r ihl ihr =>
      have hL := eval_liftChild_sourceZero (R := R) false (upperSource l)
      have hR := eval_liftChild_sourceZero (R := R) true (upperSource r)
      simp only [upperSource]
      split <;> simp [ihl, ihr, hL, hR, sourceZero]

theorem branch_sourceGenerators_embed (l r : Tree) (side : Bool) (i : SourceIndex)
    (hi : i ≠ rootSourceIndex) :
    sourceGenerators (R := R) (.branch l r) (embedSource side i) =
      MvPolynomial.rename (prefixAddress side)
        (sourceGenerators (R := R) (if side then r else l) i) := by
  cases i with
  | inl p => simp [sourceGenerators, embedSource, prefixAddress]
  | inr q =>
      cases q with
      | root => exact (hi rfl).elim
      | leaf p =>
          have hs : subtree (.branch l r) (side :: p) =
              subtree (if side then r else l) p := subtree_prefix_child l r side p
          cases hsub : subtree (if side then r else l) p with
          | none => simp [sourceGenerators, embedSource, embedPort, generator, hs, hsub]
          | some s => cases s <;> simp [sourceGenerators, embedSource, embedPort,
              generator, hs, hsub, prefixAddress]
      | forward p =>
          have hs : subtree (.branch l r) (side :: p) =
              subtree (if side then r else l) p := subtree_prefix_child l r side p
          cases hsub : subtree (if side then r else l) p with
          | none => simp [sourceGenerators, embedSource, embedPort, generator, hs, hsub]
          | some s => cases s <;> simp [sourceGenerators, embedSource, embedPort,
              generator, hs, hsub, prefixAddress]
      | left p =>
          have hs : subtree (.branch l r) (side :: p) =
              subtree (if side then r else l) p := subtree_prefix_child l r side p
          cases hsub : subtree (if side then r else l) p with
          | none => simp [sourceGenerators, embedSource, embedPort, generator, hs, hsub]
          | some s => cases s <;> simp [sourceGenerators, embedSource, embedPort,
              generator, hs, hsub, prefixAddress]
      | right p =>
          have hs : subtree (.branch l r) (side :: p) =
              subtree (if side then r else l) p := subtree_prefix_child l r side p
          cases hsub : subtree (if side then r else l) p with
          | none => simp [sourceGenerators, embedSource, embedPort, generator, hs, hsub]
          | some s => cases s <;> simp [sourceGenerators, embedSource, embedPort,
              generator, hs, hsub, prefixAddress]
      | boolean p =>
          have hs : subtree (.branch l r) (side :: p) =
              subtree (if side then r else l) p := subtree_prefix_child l r side p
          cases hsub : subtree (if side then r else l) p with
          | none => simp [sourceGenerators, embedSource, embedPort, generator, hs, hsub]
          | some s => simp [sourceGenerators, embedSource, embedPort, generator,
              hs, hsub, prefixAddress]

/-- Generator evaluation commutes with lifting a child polynomial. -/
theorem eval_liftChild_generators (l r : Tree) (side : Bool)
    (p : MvPolynomial SourceIndex R) (hroot : rootSourceIndex ∉ p.vars) :
    eval₂ C (sourceGenerators (.branch l r)) (liftChild side p) =
      MvPolynomial.rename (prefixAddress side)
        (eval₂ C (sourceGenerators (if side then r else l)) p) := by
  rw [liftChild, MvPolynomial.eval₂_rename]
  let f : MvPolynomial Address R →+* MvPolynomial Address R :=
    (MvPolynomial.rename (prefixAddress side)).toRingHom
  have hvars : ∀ {i : SourceIndex} {c : SourceIndex →₀ ℕ},
      i ∈ c.support → coeff c p ≠ 0 →
      sourceGenerators (R := R) (.branch l r) (embedSource side i) =
        f (sourceGenerators (R := R) (if side then r else l) i) := by
    intro i c hc hcoeff
    by_cases hiz : i = rootSourceIndex
    · subst i
      have hi : rootSourceIndex ∈ p.vars :=
        (mem_vars_iff_mem_support rootSourceIndex).mpr
          ⟨c, Finsupp.mem_support_iff.mpr hcoeff, hc⟩
      exact (hroot hi).elim
    · simpa [f] using branch_sourceGenerators_embed (R := R) l r side i hiz
  calc
    eval₂ C (sourceGenerators (R := R) (.branch l r) ∘ embedSource side) p =
        eval₂ C (f ∘ sourceGenerators (R := R) (if side then r else l)) p := by
      apply MvPolynomial.eval₂_congr C
      intro i c hc hcoeff
      exact hvars hc hcoeff
    _ = MvPolynomial.rename (prefixAddress side)
        (eval₂ C (sourceGenerators (R := R) (if side then r else l)) p) :=
      eval₂_rename_output (R := R) (prefixAddress side)
        (sourceGenerators (R := R) (if side then r else l)) p

/-- The recursive source polynomial evaluates to `1-X(root)` on the gates. -/
theorem upperSource_generators [Nontrivial R] (t : Tree) :
    eval₂ C (sourceGenerators (R := R) t) (upperSource (R := R) t) = 1 - X [] := by
  induction t with
  | leaf => simp [upperSource, sourceGenerators, generator, subtree]
  | branch l r ihl ihr =>
      have hL := eval_liftChild_generators (R := R) l r false (upperSource l)
        (upperSource_root_not_mem_vars (R := R) l)
      have hR := eval_liftChild_generators (R := R) l r true (upperSource r)
        (upperSource_root_not_mem_vars (R := R) r)
      simp only [upperSource]
      split
      · have hla : MvPolynomial.rename (prefixAddress false)
            (eval₂ C (sourceGenerators (R := R) l) (upperSource l)) =
            1 - X [false] := by
          simpa [prefixAddress] using congrArg (MvPolynomial.rename (prefixAddress false)) ihl
        have hra : MvPolynomial.rename (prefixAddress true)
            (eval₂ C (sourceGenerators (R := R) r) (upperSource r)) =
            1 - X [true] := by
          simpa [prefixAddress] using congrArg (MvPolynomial.rename (prefixAddress true)) ihr
        rw [eval₂_add, eval₂_add, eval₂_sub, eval₂_mul, eval₂_sub, eval₂_X,
          eval₂_X, eval₂_X, hL, hR]
        simp [sourceGenerators, generator, subtree, hla, hra, prefixAddress]
        exact branch_polynomial_identity
          (X [false] : MvPolynomial Address R) (X [true]) (X [])
      · have hra : MvPolynomial.rename (prefixAddress true)
            (eval₂ C (sourceGenerators (R := R) r) (upperSource r)) =
            1 - X [true] := by
          simpa [prefixAddress] using congrArg (MvPolynomial.rename (prefixAddress true)) ihr
        have hla : MvPolynomial.rename (prefixAddress false)
            (eval₂ C (sourceGenerators (R := R) l) (upperSource l)) =
            1 - X [false] := by
          simpa [prefixAddress] using congrArg (MvPolynomial.rename (prefixAddress false)) ihl
        rw [eval₂_add, eval₂_add, eval₂_sub, eval₂_mul, eval₂_sub, eval₂_X,
          eval₂_X, eval₂_X, hR, hL]
        simp [sourceGenerators, generator, subtree, hla, hra, prefixAddress]
        exact branch_polynomial_identity_swapped
          (X [false] : MvPolynomial Address R) (X [true]) (X [])

/-- Renaming source variables cannot increase total degree. -/
theorem liftChild_totalDegree_le (side : Bool) (p : MvPolynomial SourceIndex R) :
    (liftChild side p).totalDegree ≤ p.totalDegree :=
  totalDegree_rename_le (embedSource side) p

/-- The constructed polynomial cannot be constant: its two evaluations differ. -/
theorem upperSource_degree_pos [Nontrivial R] (t : Tree) :
    0 < (upperSource (R := R) t).totalDegree := by
  by_contra hpos
  have hdeg : (upperSource (R := R) t).totalDegree = 0 := Nat.eq_zero_of_not_pos hpos
  have hc : upperSource (R := R) t = C ((upperSource (R := R) t).coeff 0) :=
    (totalDegree_eq_zero_iff_eq_C).mp hdeg
  have hz := upperSource_sourceZero (R := R) t
  have hg := upperSource_generators (R := R) t
  rw [hc, eval₂_C] at hz hg
  rw [hz] at hg
  have hne : (1 - X ([] : Address) : MvPolynomial Address R) ≠ 0 := by
    intro heq
    have hcoeff := congrArg
      (MvPolynomial.coeff (Finsupp.single ([] : Address) 1)) heq
    have hsingle : (0 : Address →₀ ℕ) ≠ Finsupp.single ([] : Address) 1 := by
      intro h
      have := congrArg (fun e : Address →₀ ℕ => e []) h
      simp at this
    simp [coeff_one, coeff_X, hsingle, eq_comm] at hcoeff
  exact hne hg.symm

/-- Inductive degree accounting for the recursive source polynomial. -/
theorem upperSource_totalDegree_le [Nontrivial R] (t : Tree) :
    (upperSource (R := R) t).totalDegree ≤ strahler t := by
  induction t with
  | leaf => simp [upperSource, strahler]
  | branch l r ihl ihr =>
      have hdlpos := upperSource_degree_pos (R := R) l
      have hdrpos := upperSource_degree_pos (R := R) r
      have hleft (side : Bool) :
          ((liftChild (R := R) side (upperSource (R := R) l) -
            (X (.inr (Port.left [])) : MvPolynomial SourceIndex R)) :
            MvPolynomial SourceIndex R).totalDegree ≤
            (upperSource (R := R) l).totalDegree := by
        calc
          _ ≤ max (liftChild (R := R) side (upperSource (R := R) l)).totalDegree
              (X (.inr (Port.left [])) : MvPolynomial SourceIndex R).totalDegree :=
            totalDegree_sub (liftChild (R := R) side (upperSource (R := R) l))
              (X (.inr (Port.left [])) : MvPolynomial SourceIndex R)
          _ ≤ (upperSource l).totalDegree := max_le
            (liftChild_totalDegree_le (R := R) side (upperSource l))
            (by simp [totalDegree_X]; omega)
      have hright (side : Bool) :
          ((liftChild (R := R) side (upperSource (R := R) r) -
            (X (.inr (Port.right [])) : MvPolynomial SourceIndex R)) :
            MvPolynomial SourceIndex R).totalDegree ≤
            (upperSource (R := R) r).totalDegree := by
        calc
          _ ≤ max (liftChild (R := R) side (upperSource r)).totalDegree
              (X (.inr (Port.right [])) : MvPolynomial SourceIndex R).totalDegree :=
            totalDegree_sub (liftChild (R := R) side (upperSource (R := R) r))
              (X (.inr (Port.right [])) : MvPolynomial SourceIndex R)
          _ ≤ (upperSource r).totalDegree := max_le
            (liftChild_totalDegree_le (R := R) side (upperSource r))
            (by simp [totalDegree_X]; omega)
      simp only [upperSource]
      split
      · have hprod : ((X (.inl [false]) : MvPolynomial SourceIndex R) *
            (liftChild (R := R) true (upperSource (R := R) r) -
              (X (.inr (Port.right [])) : MvPolynomial SourceIndex R))).totalDegree ≤
              (upperSource (R := R) r).totalDegree + 1 := by
          calc
            _ ≤ (X (.inl [false]) : MvPolynomial SourceIndex R).totalDegree +
                (liftChild (R := R) true (upperSource (R := R) r) -
                  (X (.inr (Port.right [])) : MvPolynomial SourceIndex R)).totalDegree :=
                  totalDegree_mul _ _
            _ ≤ 1 + (upperSource r).totalDegree := Nat.add_le_add
                (by simp [totalDegree_X]) (hright true)
            _ = (upperSource r).totalDegree + 1 := Nat.add_comm _ _
        have hleftSum :
            ((X (.inr (Port.forward [])) : MvPolynomial SourceIndex R) +
              (liftChild (R := R) false (upperSource (R := R) l) -
                (X (.inr (Port.left [])) : MvPolynomial SourceIndex R))).totalDegree ≤
              max 1 (upperSource (R := R) l).totalDegree := by
          calc
            _ ≤ max (X (.inr (Port.forward [])) : MvPolynomial SourceIndex R).totalDegree
                (liftChild (R := R) false (upperSource (R := R) l) -
                  (X (.inr (Port.left [])) : MvPolynomial SourceIndex R)).totalDegree :=
              totalDegree_add _ _
            _ ≤ max 1 (upperSource (R := R) l).totalDegree := max_le
              (by simp [totalDegree_X]) ((hleft false).trans (Nat.le_max_right _ _))
        have hsum : ((X (.inr (Port.forward [])) : MvPolynomial SourceIndex R) +
            (liftChild (R := R) false (upperSource (R := R) l) -
              (X (.inr (Port.left [])) : MvPolynomial SourceIndex R)) +
            (X (.inl [false]) : MvPolynomial SourceIndex R) *
              (liftChild (R := R) true (upperSource (R := R) r) -
                (X (.inr (Port.right [])) : MvPolynomial SourceIndex R))).totalDegree ≤
              max (upperSource (R := R) l).totalDegree
                ((upperSource (R := R) r).totalDegree + 1) := by
          calc
            _ ≤ max (max 1 (upperSource (R := R) l).totalDegree)
                ((upperSource (R := R) r).totalDegree + 1) := by
              calc
                _ ≤ max
                    (((X (.inr (Port.forward [])) : MvPolynomial SourceIndex R) +
                      (liftChild (R := R) false (upperSource (R := R) l) -
                        (X (.inr (Port.left [])) : MvPolynomial SourceIndex R))).totalDegree)
                    (((X (.inl [false]) : MvPolynomial SourceIndex R) *
                      (liftChild (R := R) true (upperSource (R := R) r) -
                        (X (.inr (Port.right [])) : MvPolynomial SourceIndex R))).totalDegree) :=
                  totalDegree_add _ _
                _ ≤ max (max 1 (upperSource (R := R) l).totalDegree)
                    ((upperSource (R := R) r).totalDegree + 1) := by
                  apply max_le
                  · exact hleftSum.trans (Nat.le_max_left _ _)
                  · exact hprod.trans (Nat.le_max_right _ _)
            _ = max (upperSource (R := R) l).totalDegree
                ((upperSource (R := R) r).totalDegree + 1) := by
              rw [Nat.max_eq_right (Nat.succ_le_iff.mpr hdlpos)]
        have hcost : max (upperSource (R := R) l).totalDegree
              ((upperSource (R := R) r).totalDegree + 1) ≤
            strahler (.branch l r) := by
          by_cases heq : strahler l = strahler r
          · simp [strahler, heq]
            omega
          · have hlt : strahler r < strahler l := by omega
            simp [strahler, heq, max_eq_left (Nat.le_of_lt hlt)]
            omega
        exact hsum.trans hcost
      · have hprod : ((X (.inl [true]) : MvPolynomial SourceIndex R) *
            (liftChild (R := R) false (upperSource (R := R) l) -
              (X (.inr (Port.left [])) : MvPolynomial SourceIndex R))).totalDegree ≤
              (upperSource (R := R) l).totalDegree + 1 := by
          calc
            _ ≤ (X (.inl [true]) : MvPolynomial SourceIndex R).totalDegree +
                (liftChild (R := R) false (upperSource (R := R) l) -
                  (X (.inr (Port.left [])) : MvPolynomial SourceIndex R)).totalDegree :=
                  totalDegree_mul _ _
            _ ≤ 1 + (upperSource (R := R) l).totalDegree := Nat.add_le_add
                (by simp [totalDegree_X]) (hleft false)
            _ = (upperSource (R := R) l).totalDegree + 1 := Nat.add_comm _ _
        have hrightSum :
            ((X (.inr (Port.forward [])) : MvPolynomial SourceIndex R) +
              (liftChild (R := R) true (upperSource (R := R) r) -
                (X (.inr (Port.right [])) : MvPolynomial SourceIndex R))).totalDegree ≤
              max 1 (upperSource (R := R) r).totalDegree := by
          calc
            _ ≤ max (X (.inr (Port.forward [])) : MvPolynomial SourceIndex R).totalDegree
                (liftChild (R := R) true (upperSource (R := R) r) -
                  (X (.inr (Port.right [])) : MvPolynomial SourceIndex R)).totalDegree :=
              totalDegree_add _ _
            _ ≤ max 1 (upperSource (R := R) r).totalDegree := max_le
              (by simp [totalDegree_X]) ((hright true).trans (Nat.le_max_right _ _))
        have hsum : ((X (.inr (Port.forward [])) : MvPolynomial SourceIndex R) +
            (liftChild (R := R) true (upperSource (R := R) r) -
              (X (.inr (Port.right [])) : MvPolynomial SourceIndex R)) +
            (X (.inl [true]) : MvPolynomial SourceIndex R) *
              (liftChild (R := R) false (upperSource (R := R) l) -
                (X (.inr (Port.left [])) : MvPolynomial SourceIndex R))).totalDegree ≤
              max (upperSource (R := R) r).totalDegree
                ((upperSource (R := R) l).totalDegree + 1) := by
          calc
            _ ≤ max (max 1 (upperSource (R := R) r).totalDegree)
                ((upperSource (R := R) l).totalDegree + 1) := by
              calc
                _ ≤ max
                    (((X (.inr (Port.forward [])) : MvPolynomial SourceIndex R) +
                      (liftChild (R := R) true (upperSource (R := R) r) -
                        (X (.inr (Port.right [])) : MvPolynomial SourceIndex R))).totalDegree)
                    (((X (.inl [true]) : MvPolynomial SourceIndex R) *
                      (liftChild (R := R) false (upperSource (R := R) l) -
                        (X (.inr (Port.left [])) : MvPolynomial SourceIndex R))).totalDegree) :=
                  totalDegree_add _ _
                _ ≤ max (max 1 (upperSource (R := R) r).totalDegree)
                    ((upperSource (R := R) l).totalDegree + 1) := by
                  apply max_le
                  · exact hrightSum.trans (Nat.le_max_left _ _)
                  · exact hprod.trans (Nat.le_max_right _ _)
            _ = max (upperSource (R := R) r).totalDegree
                ((upperSource (R := R) l).totalDegree + 1) := by
              rw [Nat.max_eq_right (Nat.succ_le_iff.mpr hdrpos)]
        have hcost : max (upperSource (R := R) r).totalDegree
              ((upperSource (R := R) l).totalDegree + 1) ≤
            strahler (.branch l r) := by
          have hlt : strahler l < strahler r := by omega
          rw [strahler_branch_eq_of_ne l r (ne_of_lt hlt)]
          rw [max_eq_right (Nat.le_of_lt hlt)]
          apply max_le
          · exact ihr
          · omega
        exact hsum.trans hcost

noncomputable def upperCertificate (t : Tree) : MvPolynomial SourceIndex R :=
  X (.inr Port.root) + upperSource (R := R) t

theorem upperCertificate_valid [Nontrivial R] (t : Tree) :
    isCertificate (R := R) t (upperCertificate (R := R) t) := by
  constructor
  · rw [upperCertificate, eval₂_add, eval₂_X, upperSource_sourceZero]
    simp [sourceZero]
  · rw [upperCertificate, eval₂_add, eval₂_X, upperSource_generators]
    simp [sourceGenerators, generator]

theorem upperCertificate_degree_le [Nontrivial R] (t : Tree) :
    (upperCertificate (R := R) t).totalDegree ≤ strahler t := by
  rw [upperCertificate]
  apply (totalDegree_add _ _).trans
  apply max_le
  · have hx : (X (.inr Port.root : SourceIndex) : MvPolynomial SourceIndex R).totalDegree = 1 := by
      simp [totalDegree_X]
    rw [hx]
    exact Nat.succ_le_iff.mpr (strahler_pos t)
  · exact upperSource_totalDegree_le (R := R) t

theorem upper_general_certificate_bound [Nontrivial R] (t : Tree) :
    ∃ c : MvPolynomial SourceIndex R,
      isCertificate (R := R) t c ∧ c.totalDegree ≤ strahler t :=
  ⟨upperCertificate (R := R) t, upperCertificate_valid (R := R) t,
    upperCertificate_degree_le (R := R) t⟩

end AndTreeIPS


-- Source module: Skeleton

set_option autoImplicit false

namespace AndTreeIPS

/-- A perfect binary tree of height `k` is present as a topological subtree.
    Single-child steps may be skipped, while branch children remain disjoint. -/
inductive ContainsPerfect : ℕ → Tree → Prop where
  | zero (t : Tree) : ContainsPerfect 0 t
  | left {k : ℕ} {l r : Tree} : ContainsPerfect k l → ContainsPerfect k (.branch l r)
  | right {k : ℕ} {l r : Tree} : ContainsPerfect k r → ContainsPerfect k (.branch l r)
  | fork {k : ℕ} {l r : Tree} :
      ContainsPerfect k l → ContainsPerfect k r → ContainsPerfect (k + 1) (.branch l r)

theorem ContainsPerfect.le_strahler {k : ℕ} {t : Tree} (h : ContainsPerfect k t) :
    k + 1 ≤ strahler t := by
  induction h with
  | zero t => have := strahler_pos t; omega
  | left h ih => exact ih.trans (strahler_left_le_branch _ _)
  | right h ih => exact ih.trans (strahler_right_le_branch _ _)
  | fork hl hr ihl ihr =>
      simp only [strahler]
      split <;> omega

theorem containsPerfect_of_le (t : Tree) : ∀ k : ℕ,
    k + 1 ≤ strahler t → ContainsPerfect k t := by
  induction t with
  | leaf =>
      intro k hk
      have hz : k = 0 := by simp [strahler] at hk; omega
      subst k
      exact ContainsPerfect.zero _
  | branch l r ihl ihr =>
      intro k hk
      cases k with
      | zero => exact ContainsPerfect.zero _
      | succ k =>
          simp only [strahler] at hk
          by_cases heq : strahler l = strahler r
          · rw [if_pos heq] at hk
            exact ContainsPerfect.fork (ihl k (by omega)) (ihr k (by omega))
          · rw [if_neg heq] at hk
            by_cases hle : strahler l ≤ strahler r
            · rw [max_eq_right hle] at hk
              exact ContainsPerfect.right (ihr (k + 1) hk)
            · rw [max_eq_left (by omega : strahler r ≤ strahler l)] at hk
              exact ContainsPerfect.left (ihl (k + 1) hk)

theorem containsPerfect_iff (t : Tree) (k : ℕ) :
    ContainsPerfect k t ↔ k + 1 ≤ strahler t :=
  ⟨ContainsPerfect.le_strahler, containsPerfect_of_le t k⟩

theorem containsPerfect_maximal (t : Tree) : ContainsPerfect (strahler t - 1) t :=
  containsPerfect_of_le t _ (by have := strahler_pos t; omega)

end AndTreeIPS


-- Source module: Transport

set_option autoImplicit false

namespace AndTreeIPS

open MvPolynomial
open scoped BigOperators

variable {R : Type} [CommRing R]

/-- Transport an IPS certificate along source- and input-polynomial substitutions
    that commute with both zero-placeholder and generator evaluation. This lemma
    makes no claim about source degree; a degree bound must be proved separately. -/
theorem certificate_transport (original target : Tree)
    (f : SourceIndex → MvPolynomial SourceIndex R)
    (x : Address → MvPolynomial Address R)
    (hzero : ∀ v, eval₂ C sourceZero (f v) = eval₂ C x (sourceZero v))
    (hgen : ∀ v, eval₂ C (sourceGenerators target) (f v) =
      eval₂ C x (sourceGenerators original v))
    (c : MvPolynomial SourceIndex R) (hc : isCertificate original c) :
    isCertificate target (eval₂ C f c) := by
  have hz : (eval₂Hom C sourceZero).comp (eval₂Hom C f) =
      (eval₂Hom C x).comp (eval₂Hom C sourceZero) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro v
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      exact hzero v
  have hg : (eval₂Hom C (sourceGenerators target)).comp (eval₂Hom C f) =
      (eval₂Hom C x).comp (eval₂Hom C (sourceGenerators original)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro v
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      exact hgen v
  constructor
  · have hz' := congrArg (fun h => h c) hz
    change eval₂ C sourceZero (eval₂ C f c) = eval₂ C x (eval₂ C sourceZero c) at hz'
    rw [hz', hc.1, eval₂_zero]
  · have hg' := congrArg (fun h => h c) hg
    change eval₂ C (sourceGenerators target) (eval₂ C f c) =
      eval₂ C x (eval₂ C (sourceGenerators original) c) at hg'
    rw [hg', hc.2, eval₂_one]

/-- Substituting source polynomials of degree at most one cannot increase
    joint total degree. -/
theorem substitution_totalDegree_le
    (f : SourceIndex → MvPolynomial SourceIndex R)
    (hf : ∀ v, (f v).totalDegree ≤ 1)
    (p : MvPolynomial SourceIndex R) :
    (eval₂ C f p).totalDegree ≤ p.totalDegree := by
  classical
  have hexp : (eval₂Hom C f) p =
      ∑ e ∈ p.support, (eval₂Hom C f) (monomial e (p.coeff e)) := by
    rw [← map_sum, ← p.as_sum]
  change ((eval₂Hom C f) p).totalDegree ≤ p.totalDegree
  rw [hexp]
  apply totalDegree_finsetSum_le
  intro e he
  change (eval₂ C f (monomial e (p.coeff e))).totalDegree ≤ p.totalDegree
  rw [eval₂_monomial]
  calc
    (C (p.coeff e) * e.prod (fun i k => f i ^ k)).totalDegree ≤
        (e.prod (fun i k => f i ^ k)).totalDegree := by
      have h := totalDegree_mul (C (p.coeff e)) (e.prod (fun i k => f i ^ k))
      simpa only [totalDegree_C, zero_add] using h
    _ ≤ ∑ i ∈ e.support, (f i ^ e i).totalDegree := by
      unfold Finsupp.prod
      exact totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ e.support, e i := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        (f i ^ e i).totalDegree ≤ e i * (f i).totalDegree := totalDegree_pow _ _
        _ ≤ e i := by simpa using Nat.mul_le_mul_left (e i) (hf i)
    _ = e.sum (fun _ k => k) := rfl
    _ ≤ p.totalDegree := le_totalDegree he

/-- A degree-nonincreasing certificate transport lifts a proved lower bound
    from the target system to the original system. -/
theorem lower_bound_via_transport (original target : Tree) (d : ℕ)
    (f : SourceIndex → MvPolynomial SourceIndex R)
    (x : Address → MvPolynomial Address R)
    (hzero : ∀ v, eval₂ C sourceZero (f v) = eval₂ C x (sourceZero v))
    (hgen : ∀ v, eval₂ C (sourceGenerators target) (f v) =
      eval₂ C x (sourceGenerators original v))
    (hf : ∀ v, (f v).totalDegree ≤ 1)
    (lower : ∀ c : MvPolynomial SourceIndex R, isCertificate target c →
      d ≤ c.totalDegree)
    (c : MvPolynomial SourceIndex R) (hc : isCertificate original c) :
    d ≤ c.totalDegree :=
  (lower (eval₂ C f c) (certificate_transport original target f x hzero hgen c hc)).trans
    (substitution_totalDegree_le f hf c)

end AndTreeIPS


-- Source module: DualLower

set_option autoImplicit false

namespace AndTreeIPS

open MvPolynomial
open scoped BigOperators

variable {R : Type} [CommRing R]

/-- A separating additive functional annihilating every substituted source
    monomial of degree below `d` proves the lower bound for arbitrary IPS
    certificates, including nonlinear products of placeholder variables. -/
theorem certificate_degree_lower_of_monomial_dual
    (t : Tree) (d : ℕ) (L : MvPolynomial Address R →+ R)
    (hone : L 1 ≠ 0)
    (hann : ∀ (e : SourceIndex →₀ ℕ) (a : R),
      e.sum (fun _ k => k) < d →
      L (eval₂ C (sourceGenerators t) (monomial e a) -
         eval₂ C sourceZero (monomial e a)) = 0)
    (c : MvPolynomial SourceIndex R) (hc : isCertificate t c) :
    d ≤ c.totalDegree := by
  classical
  by_contra! hsmall
  let A : MvPolynomial SourceIndex R →+* MvPolynomial Address R :=
    eval₂Hom C (sourceGenerators t)
  let B : MvPolynomial SourceIndex R →+* MvPolynomial Address R :=
    eval₂Hom C sourceZero
  have hexp : A c - B c = ∑ e ∈ c.support,
      (A (monomial e (c.coeff e)) - B (monomial e (c.coeff e))) := by
    rw [Finset.sum_sub_distrib, ← map_sum, ← map_sum, ← c.as_sum]
  have hz : L (A c - B c) = 0 := by
    rw [hexp, map_sum]
    apply Finset.sum_eq_zero
    intro e he
    apply hann e (c.coeff e)
    exact lt_of_le_of_lt (le_totalDegree he) hsmall
  have hA : A c = 1 := hc.2
  have hB : B c = 0 := hc.1
  rw [hA, hB, sub_zero] at hz
  exact hone hz

/-- If a linear functional separates one from every constraint, even an IPS
    certificate with nonlinear placeholders must have source degree at least two. -/
theorem certificate_degree_two_of_generator_dual
    (t : Tree) (L : MvPolynomial Address R →ₗ[R] R)
    (hone : L 1 ≠ 0) (hgen : ∀ q, L (generator t q) = 0)
    (c : MvPolynomial SourceIndex R) (hc : isCertificate t c) :
    2 ≤ c.totalDegree := by
  apply certificate_degree_lower_of_monomial_dual t 2 L.toAddMonoidHom hone
    ?_ c hc
  intro e a he
  have hcases : e.sum (fun _ k => k) = 0 ∨ e.sum (fun _ k => k) = 1 := by omega
  rcases hcases with hzero | hone'
  · have hz : e = 0 := (Finsupp.degree_eq_zero_iff e).mp hzero
    subst e
    simp
  · obtain ⟨v, rfl⟩ := (Finsupp.sum_eq_one_iff e).mp hone'
    cases v with
    | inl p => simp [eval₂_monomial, sourceZero, sourceGenerators]
    | inr q =>
        simp [eval₂_monomial, sourceZero, sourceGenerators, C_mul', hgen]

end AndTreeIPS


-- Source module: Prune

set_option autoImplicit false

namespace AndTreeIPS

open MvPolynomial

variable {R : Type} [Field R]

/-- Contract the parent into its retained child and set the other subtree to one. -/
def pruneAddress (side : Bool) : Address → Option Address
  | [] => some []
  | b :: p => if b = side then some p else none

inductive PrunePortImage where
  | zero : PrunePortImage
  | positive : Port → PrunePortImage
  | negative : Port → PrunePortImage

/-- The collapsed gate contributes signed Boolean placeholders. -/
def prunePort (side : Bool) : Port → PrunePortImage
  | .root => .positive .root
  | .leaf [] => .zero
  | .leaf (b :: p) => if b = side then .positive (.leaf p) else .zero
  | .forward [] => .negative (.boolean [])
  | .forward (b :: p) => if b = side then .positive (.forward p) else .zero
  | .left [] => if side = false then .negative (.boolean []) else .zero
  | .left (b :: p) => if b = side then .positive (.left p) else .zero
  | .right [] => if side = true then .negative (.boolean []) else .zero
  | .right (b :: p) => if b = side then .positive (.right p) else .zero
  | .boolean [] => .positive (.boolean [])
  | .boolean (b :: p) => if b = side then .positive (.boolean p) else .zero

noncomputable def prunePortPoly : PrunePortImage → MvPolynomial SourceIndex R
  | .zero => 0
  | .positive p => X (Sum.inr p)
  | .negative p => -X (Sum.inr p)

noncomputable def pruneSource (side : Bool) : SourceIndex → MvPolynomial SourceIndex R
  | .inl p => match pruneAddress side p with
    | some q => X (Sum.inl q)
    | none => 1
  | .inr p => prunePortPoly (prunePort side p)

noncomputable def pruneInput (side : Bool) (p : Address) : MvPolynomial Address R :=
  match pruneAddress side p with
  | some q => X q
  | none => 1

/-- Pruning preserves the zero-placeholder condition for every source variable. -/
theorem prune_zero (side : Bool) (v : SourceIndex) :
    eval₂ C sourceZero (pruneSource (R := R) side v) =
      eval₂ C (pruneInput side) (sourceZero v) := by
  cases v with
  | inl p =>
      cases h : pruneAddress side p <;>
        simp [pruneSource, pruneInput, h, sourceZero]
  | inr p =>
      cases h : prunePort side p <;>
        simp [pruneSource, prunePortPoly, h, sourceZero]

/-- The pruning map is affine in each source variable. -/
theorem prune_source_degree (side : Bool) (v : SourceIndex) :
    (pruneSource (R := R) side v).totalDegree ≤ 1 := by
  cases v with
  | inl p =>
      cases h : pruneAddress side p <;> simp [pruneSource, h]
  | inr p =>
      cases h : prunePort side p <;> simp [pruneSource, prunePortPoly, h]

/-- Pruning either child commutes with generator evaluation, including the
    Boolean corrections at the contracted parent. -/
theorem prune_generators (side : Bool) (l r : Tree) (v : SourceIndex) :
    eval₂ C (sourceGenerators (if side then r else l)) (pruneSource (R := R) side v) =
      eval₂ C (pruneInput side) (sourceGenerators (.branch l r) v) := by
  cases side <;> cases v with
  | inl p =>
      cases p with
      | nil => simp [pruneSource, pruneInput, pruneAddress, sourceGenerators]
      | cons b p => cases b <;> simp [pruneSource, pruneInput, pruneAddress, sourceGenerators]
  | inr q =>
      cases q with
      | root =>
          simp [pruneSource, prunePortPoly, prunePort, sourceGenerators,
            generator, pruneInput, pruneAddress]
      | leaf p | forward p | left p | right p | boolean p =>
          cases p with
          | nil =>
              simp [pruneSource, prunePortPoly, prunePort, sourceGenerators,
                generator, pruneInput, pruneAddress, subtree] <;> ring
          | cons b p =>
              cases b <;> cases hl : subtree l p <;> cases hr : subtree r p <;>
                simp [pruneSource, prunePortPoly, prunePort, sourceGenerators,
                  generator, pruneInput, pruneAddress, subtree, hl, hr] <;>
                try { split <;> simp_all [pruneInput, pruneAddress] }

/-- A parent certificate transports to either child without increasing degree. -/
theorem prune_certificate (side : Bool) (l r : Tree)
    (c : MvPolynomial SourceIndex R) (hc : isCertificate (.branch l r) c) :
    isCertificate (if side then r else l) (eval₂ C (pruneSource side) c) ∧
      (eval₂ C (pruneSource side) c).totalDegree ≤ c.totalDegree := by
  exact ⟨certificate_transport (.branch l r) (if side then r else l)
      (pruneSource side) (pruneInput side) (prune_zero side) (prune_generators side l r) c hc,
    substitution_totalDegree_le (pruneSource side) (prune_source_degree side) c⟩

/-- Iterated pruning transports any tree certificate to an arbitrary subtree
    without increasing degree. -/
theorem subtree_certificate (t : Tree) (p : Address) (u : Tree)
    (hs : subtree t p = some u) (c : MvPolynomial SourceIndex R)
    (hc : isCertificate t c) :
    ∃ c' : MvPolynomial SourceIndex R, isCertificate u c' ∧ c'.totalDegree ≤ c.totalDegree := by
  induction p generalizing t c with
  | nil =>
      simp only [subtree, Option.some.injEq] at hs
      subst u
      exact ⟨c, hc, le_rfl⟩
  | cons b p ih =>
      cases t with
      | leaf => simp [subtree] at hs
      | branch l r =>
          cases b with
          | false =>
              have hsub : subtree l p = some u := hs
              have hr := prune_certificate false l r c hc
              rcases ih (t := l) (c := eval₂ C (pruneSource false) c) hsub hr.1 with
                ⟨c', hc', hd'⟩
              exact ⟨c', hc', hd'.trans hr.2⟩
          | true =>
              have hsub : subtree r p = some u := hs
              have hr := prune_certificate true l r c hc
              rcases ih (t := r) (c := eval₂ C (pruneSource true) c) hsub hr.1 with
                ⟨c', hc', hd'⟩
              exact ⟨c', hc', hd'.trans hr.2⟩

end AndTreeIPS


-- Source module: Examples

namespace AndTreeIPS
namespace ExampleTrees

def perfectTree : Nat → Tree
  | 0 => .leaf
  | n + 1 => .branch (perfectTree n) (perfectTree n)

def combTree : Nat → Tree
  | 0 => .leaf
  | n + 1 => .branch .leaf (combTree n)

example : strahler (perfectTree 3) = 4 := by decide
example : strahler (combTree 7) = 2 := by decide

end ExampleTrees

end AndTreeIPS


-- Source module: ContextPrune

set_option autoImplicit false

namespace AndTreeIPS

open MvPolynomial

variable {R : Type} [Field R]

def contractAt : Tree → Address → Bool → Tree
  | .leaf, _, _ => .leaf
  | .branch l r, [], side => if side then r else l
  | .branch l r, false :: p, side => .branch (contractAt l p side) r
  | .branch l r, true :: p, side => .branch l (contractAt r p side)

/-- At the chosen context address, all other input variables are unchanged;
the discarded subtree's variables become one and the retained child's prefix
is contracted using the local pruning address map. -/
def contractAddressMap : Address → Address → Bool → Option Address
  | [], a, side => pruneAddress side a
  | _ :: _, [], _ => some []
  | a :: p, b :: q, side =>
      if a = b then (contractAddressMap p q side).map (a :: ·)
      else some (b :: q)

noncomputable def contractInput (p : Address) (side : Bool) (a : Address) :
    MvPolynomial Address R :=
  match contractAddressMap p a side with
  | some q => X q
  | none => 1

def contractPortPrefix (b : Bool) : PrunePortImage → PrunePortImage
  | .zero => .zero
  | .positive .root => .positive .root
  | .negative .root => .negative .root
  | .positive (.leaf q) => .positive (.leaf (b :: q))
  | .negative (.leaf q) => .negative (.leaf (b :: q))
  | .positive (.forward q) => .positive (.forward (b :: q))
  | .negative (.forward q) => .negative (.forward (b :: q))
  | .positive (.left q) => .positive (.left (b :: q))
  | .negative (.left q) => .negative (.left (b :: q))
  | .positive (.right q) => .positive (.right (b :: q))
  | .negative (.right q) => .negative (.right (b :: q))
  | .positive (.boolean q) => .positive (.boolean (b :: q))
  | .negative (.boolean q) => .negative (.boolean (b :: q))

def contextPrefixPort (b : Bool) : Port → Port
  | .root => .root
  | .leaf q => .leaf (b :: q)
  | .forward q => .forward (b :: q)
  | .left q => .left (b :: q)
  | .right q => .right (b :: q)
  | .boolean q => .boolean (b :: q)

def contextPrefixSource (b : Bool) : SourceIndex → SourceIndex
  | .inl q => .inl (b :: q)
  | .inr q => .inr (contextPrefixPort b q)

theorem contractPortPrefix_noRoot (b : Bool) (i : PrunePortImage)
    (hpos : i ≠ .positive .root) (hneg : i ≠ .negative .root) :
    contractPortPrefix b i ≠ .positive .root ∧
      contractPortPrefix b i ≠ .negative .root := by
  cases i with
  | zero => simp [contractPortPrefix]
  | positive q =>
      cases q <;> simp [contractPortPrefix] at hpos ⊢
  | negative q =>
      cases q <;> simp [contractPortPrefix] at hneg ⊢

def contractPortAt : Address → Bool → Port → PrunePortImage
  | [], side, port => prunePort side port
  | _ :: _, _, .root => .positive .root
  | _ :: _, _, .leaf [] => .positive (.leaf [])
  | a :: p, side, .leaf (b :: q) =>
      if a = b then contractPortPrefix a (contractPortAt p side (.leaf q))
      else .positive (.leaf (b :: q))
  | _ :: _, _, .forward [] => .positive (.forward [])
  | a :: p, side, .forward (b :: q) =>
      if a = b then contractPortPrefix a (contractPortAt p side (.forward q))
      else .positive (.forward (b :: q))
  | _ :: _, _, .left [] => .positive (.left [])
  | a :: p, side, .left (b :: q) =>
      if a = b then contractPortPrefix a (contractPortAt p side (.left q))
      else .positive (.left (b :: q))
  | _ :: _, _, .right [] => .positive (.right [])
  | a :: p, side, .right (b :: q) =>
      if a = b then contractPortPrefix a (contractPortAt p side (.right q))
      else .positive (.right (b :: q))
  | _ :: _, _, .boolean [] => .positive (.boolean [])
  | a :: p, side, .boolean (b :: q) =>
      if a = b then contractPortPrefix a (contractPortAt p side (.boolean q))
      else .positive (.boolean (b :: q))

theorem contractPortAt_noRoot (p : Address) (side : Bool) (q : Port)
    (hq : q ≠ .root) :
    contractPortAt p side q ≠ .positive .root ∧
      contractPortAt p side q ≠ .negative .root := by
  induction p generalizing q with
  | nil =>
      cases q with
      | root => contradiction
      | leaf z =>
          cases z with
          | nil => simp [contractPortAt, prunePort]
          | cons b z => cases b <;> cases side <;> simp [contractPortAt, prunePort]
      | forward z =>
          cases z with
          | nil => simp [contractPortAt, prunePort]
          | cons b z => cases b <;> cases side <;> simp [contractPortAt, prunePort]
      | left z =>
          cases z with
          | nil => cases side <;> simp [contractPortAt, prunePort]
          | cons b z => cases b <;> cases side <;> simp [contractPortAt, prunePort]
      | right z =>
          cases z with
          | nil => cases side <;> simp [contractPortAt, prunePort]
          | cons b z => cases b <;> cases side <;> simp [contractPortAt, prunePort]
      | boolean z =>
          cases z with
          | nil => simp [contractPortAt, prunePort]
          | cons b z => cases b <;> cases side <;> simp [contractPortAt, prunePort]
  | cons a p ih =>
      cases q with
      | root => contradiction
      | leaf z =>
          cases z with
          | nil => simp [contractPortAt]
          | cons b z =>
              by_cases hab : a = b
              · subst b
                have hi := ih (.leaf z) (by simp)
                simpa [contractPortAt] using
                  contractPortPrefix_noRoot a (contractPortAt p side (.leaf z)) hi.1 hi.2
              · simp [contractPortAt, hab]
      | forward z =>
          cases z with
          | nil => simp [contractPortAt]
          | cons b z =>
              by_cases hab : a = b
              · subst b
                have hi := ih (.forward z) (by simp)
                simpa [contractPortAt] using
                  contractPortPrefix_noRoot a (contractPortAt p side (.forward z)) hi.1 hi.2
              · simp [contractPortAt, hab]
      | left z =>
          cases z with
          | nil => simp [contractPortAt]
          | cons b z =>
              by_cases hab : a = b
              · subst b
                have hi := ih (.left z) (by simp)
                simpa [contractPortAt] using
                  contractPortPrefix_noRoot a (contractPortAt p side (.left z)) hi.1 hi.2
              · simp [contractPortAt, hab]
      | right z =>
          cases z with
          | nil => simp [contractPortAt]
          | cons b z =>
              by_cases hab : a = b
              · subst b
                have hi := ih (.right z) (by simp)
                simpa [contractPortAt] using
                  contractPortPrefix_noRoot a (contractPortAt p side (.right z)) hi.1 hi.2
              · simp [contractPortAt, hab]
      | boolean z =>
          cases z with
          | nil => simp [contractPortAt]
          | cons b z =>
              by_cases hab : a = b
              · subst b
                have hi := ih (.boolean z) (by simp)
                simpa [contractPortAt] using
                  contractPortPrefix_noRoot a (contractPortAt p side (.boolean z)) hi.1 hi.2
              · simp [contractPortAt, hab]

theorem contractAddressMap_prefix (b : Bool) (p a : Address) (side : Bool) :
    contractAddressMap (b :: p) (b :: a) side =
      (contractAddressMap p a side).map (b :: ·) := by
  simp [contractAddressMap]

theorem contractInput_prefix (b : Bool) (p a : Address) (side : Bool) :
    contractInput (R := R) (b :: p) side (b :: a) =
      MvPolynomial.rename (fun q => b :: q) (contractInput (R := R) p side a) := by
  cases h : contractAddressMap p a side <;>
    simp [contractInput, contractAddressMap_prefix, h]

theorem contractPortAt_root (p : Address) (side : Bool) :
    contractPortAt p side .root = .positive .root := by
  cases p <;> simp [contractPortAt, prunePort]

theorem contractPortAt_prefix (b : Bool) (p : Address) (side : Bool) (q : Port) :
    contractPortAt (b :: p) side (contextPrefixPort b q) =
      contractPortPrefix b (contractPortAt p side q) := by
  cases q with
  | root => simp [contextPrefixPort, contractPortAt_root, contractPortPrefix]
  | leaf a => cases a <;> simp [contextPrefixPort, contractPortAt, contractPortPrefix]
  | forward a => cases a <;> simp [contextPrefixPort, contractPortAt, contractPortPrefix]
  | left a => cases a <;> simp [contextPrefixPort, contractPortAt, contractPortPrefix]
  | right a => cases a <;> simp [contextPrefixPort, contractPortAt, contractPortPrefix]
  | boolean a => cases a <;> simp [contextPrefixPort, contractPortAt, contractPortPrefix]

noncomputable def contractPortPoly : PrunePortImage → MvPolynomial SourceIndex R
  | .zero => 0
  | .positive p => X (Sum.inr p)
  | .negative p => -X (Sum.inr p)

noncomputable def contractSource (p : Address) (side : Bool) : SourceIndex →
    MvPolynomial SourceIndex R
  | .inl a =>
      match contractAddressMap p a side with
      | some q => X (Sum.inl q)
      | none => 1
  | .inr q => contractPortPoly (contractPortAt p side q)

theorem contractPortPoly_prefix (b : Bool) (i : PrunePortImage) :
    contractPortPoly (R := R) (contractPortPrefix b i) =
      MvPolynomial.rename (contextPrefixSource b)
        (contractPortPoly (R := R) i) := by
  cases i with
  | zero => simp [contractPortPoly, contractPortPrefix]
  | positive q => cases q <;>
      simp [contractPortPoly, contractPortPrefix, contextPrefixSource, contextPrefixPort]
  | negative q => cases q <;>
      simp [contractPortPoly, contractPortPrefix, contextPrefixSource, contextPrefixPort]

theorem contractSource_prefix (b : Bool) (p : Address) (side : Bool)
    (v : SourceIndex) :
    contractSource (R := R) (b :: p) side (contextPrefixSource b v) =
      MvPolynomial.rename (contextPrefixSource b)
        (contractSource (R := R) p side v) := by
  cases v with
  | inl a =>
      cases h : contractAddressMap p a side <;>
        simp [contractSource, contextPrefixSource, contractAddressMap_prefix, h]
  | inr q =>
      simp [contractSource, contextPrefixSource, contractPortAt_prefix,
        contractPortPoly_prefix]

theorem generator_contextPrefix (b : Bool) (l r : Tree) (q : Port)
    (hq : q ≠ .root) :
    generator (R := R) (.branch l r) (contextPrefixPort b q) =
      MvPolynomial.rename (R := R) (fun a => b :: a)
        (generator (R := R) (if b then r else l) q) := by
  cases q with
  | root => contradiction
  | leaf a =>
      cases b with
      | false =>
          cases h : subtree l a with
          | none =>
              simp only [generator, contextPrefixPort, subtree]
              conv_rhs => arg 2; simp [h]
              simp [h]
          | some t =>
              simp only [generator, contextPrefixPort, subtree]
              conv_rhs => arg 2; simp [h]
              cases t <;> simp [MvPolynomial.rename_X, h]
      | true =>
          cases h : subtree r a with
          | none => simp [generator, contextPrefixPort, subtree, h]
          | some t => cases t <;> simp [generator, contextPrefixPort, subtree, h]
  | forward a =>
      cases b with
      | false =>
          cases h : subtree l a with
          | none => simp [generator, contextPrefixPort, subtree, h]
          | some t => cases t <;> simp [generator, contextPrefixPort, subtree, h]
      | true =>
          cases h : subtree r a with
          | none => simp [generator, contextPrefixPort, subtree, h]
          | some t => cases t <;> simp [generator, contextPrefixPort, subtree, h]
  | left a =>
      cases b with
      | false =>
          cases h : subtree l a with
          | none => simp [generator, contextPrefixPort, subtree, h]
          | some t => cases t <;> simp [generator, contextPrefixPort, subtree, h]
      | true =>
          cases h : subtree r a with
          | none => simp [generator, contextPrefixPort, subtree, h]
          | some t => cases t <;> simp [generator, contextPrefixPort, subtree, h]
  | right a =>
      cases b with
      | false =>
          cases h : subtree l a with
          | none => simp [generator, contextPrefixPort, subtree, h]
          | some t => cases t <;> simp [generator, contextPrefixPort, subtree, h]
      | true =>
          cases h : subtree r a with
          | none => simp [generator, contextPrefixPort, subtree, h]
          | some t => cases t <;> simp [generator, contextPrefixPort, subtree, h]
  | boolean a =>
      cases b with
      | false =>
          cases h : subtree l a with
          | none => simp [generator, contextPrefixPort, subtree, h]
          | some t => simp [generator, contextPrefixPort, subtree, h]
      | true =>
          cases h : subtree r a with
          | none => simp [generator, contextPrefixPort, subtree, h]
          | some t => simp [generator, contextPrefixPort, subtree, h]

theorem eval_contractPortPrefix (b : Bool) (l r : Tree) (i : PrunePortImage)
    (hpos : i ≠ .positive .root) (hneg : i ≠ .negative .root) :
    eval₂ C (sourceGenerators (R := R) (.branch l r))
        (contractPortPoly (R := R) (contractPortPrefix b i)) =
      MvPolynomial.rename (fun a => b :: a)
        (eval₂ C (sourceGenerators (R := R) (if b then r else l))
          (contractPortPoly (R := R) i)) := by
  cases i with
  | zero => simp [contractPortPrefix, contractPortPoly]
  | positive q =>
      cases q with
      | root => exact False.elim (hpos rfl)
      | leaf a =>
          simpa [contractPortPrefix, contractPortPoly, sourceGenerators, contextPrefixPort] using
            generator_contextPrefix (R := R) b l r (.leaf a) (by simp)
      | forward a =>
          simpa [contractPortPrefix, contractPortPoly, sourceGenerators, contextPrefixPort] using
            generator_contextPrefix (R := R) b l r (.forward a) (by simp)
      | left a =>
          simpa [contractPortPrefix, contractPortPoly, sourceGenerators, contextPrefixPort] using
            generator_contextPrefix (R := R) b l r (.left a) (by simp)
      | right a =>
          simpa [contractPortPrefix, contractPortPoly, sourceGenerators, contextPrefixPort] using
            generator_contextPrefix (R := R) b l r (.right a) (by simp)
      | boolean a =>
          simpa [contractPortPrefix, contractPortPoly, sourceGenerators, contextPrefixPort] using
            generator_contextPrefix (R := R) b l r (.boolean a) (by simp)
  | negative q =>
      cases q with
      | root => exact False.elim (hneg rfl)
      | leaf a =>
          simpa [contractPortPrefix, contractPortPoly, sourceGenerators, contextPrefixPort] using
            congrArg Neg.neg
              (generator_contextPrefix (R := R) b l r (.leaf a) (by simp))
      | forward a =>
          simpa [contractPortPrefix, contractPortPoly, sourceGenerators, contextPrefixPort] using
            congrArg Neg.neg
              (generator_contextPrefix (R := R) b l r (.forward a) (by simp))
      | left a =>
          simpa [contractPortPrefix, contractPortPoly, sourceGenerators, contextPrefixPort] using
            congrArg Neg.neg
              (generator_contextPrefix (R := R) b l r (.left a) (by simp))
      | right a =>
          simpa [contractPortPrefix, contractPortPoly, sourceGenerators, contextPrefixPort] using
            congrArg Neg.neg
              (generator_contextPrefix (R := R) b l r (.right a) (by simp))
      | boolean a =>
          simpa [contractPortPrefix, contractPortPoly, sourceGenerators, contextPrefixPort] using
            congrArg Neg.neg
              (generator_contextPrefix (R := R) b l r (.boolean a) (by simp))

theorem contract_zero (p : Address) (side : Bool) (v : SourceIndex) :
    eval₂ C (sourceZero (R := R)) (contractSource (R := R) p side v) =
      eval₂ C (contractInput (R := R) p side) (sourceZero (R := R) v) := by
  cases v with
  | inl a =>
      cases h : contractAddressMap p a side <;>
        simp [contractSource, contractInput, sourceZero, h]
  | inr q =>
      cases h : contractPortAt p side q <;>
        simp [contractSource, contractPortPoly, sourceZero, h]

theorem contractSource_degree (p : Address) (side : Bool) (v : SourceIndex) :
    (contractSource (R := R) p side v).totalDegree ≤ 1 := by
  cases v with
  | inl a =>
      cases h : contractAddressMap p a side <;>
        simp [contractSource, h]
  | inr q =>
      cases h : contractPortAt p side q <;>
        simp [contractSource, contractPortPoly, h]

theorem contractInput_degree (p : Address) (side : Bool) (a : Address) :
    (contractInput (R := R) p side a).totalDegree ≤ 1 := by
  cases h : contractAddressMap p a side <;>
    simp [contractInput, h]

theorem context_eval₂_rename_output {α : Type}
    (f : Address → Address) (g : α → MvPolynomial Address R)
    (s : MvPolynomial α R) :
    eval₂ C (MvPolynomial.rename f ∘ g) s =
      MvPolynomial.rename f (eval₂ C g s) := by
  let k : MvPolynomial Address R →+* MvPolynomial Address R :=
    (MvPolynomial.rename f).toRingHom
  have hk : k.comp C = C := by
    ext a
    simp [k]
  calc
    eval₂ C (k ∘ g) s = eval₂ k (k ∘ g) (MvPolynomial.map C s) := by
      rw [MvPolynomial.eval₂_map, hk]
    _ = k (eval₂ C g s) := by
      simpa [k] using (MvPolynomial.eval₂_comp_right k C g s).symm

theorem contractInput_eval_prefix (b : Bool) (p : Address) (side : Bool)
    (s : MvPolynomial Address R) :
    eval₂ C (contractInput (R := R) (b :: p) side)
        (MvPolynomial.rename (fun a => b :: a) s) =
      MvPolynomial.rename (fun a => b :: a)
        (eval₂ C (contractInput (R := R) p side) s) := by
  have hfun :
      contractInput (R := R) (b :: p) side ∘ (fun a => b :: a) =
        MvPolynomial.rename (fun a => b :: a) ∘ contractInput (R := R) p side := by
    funext a
    exact contractInput_prefix b p a side
  calc
    eval₂ C (contractInput (R := R) (b :: p) side)
        (MvPolynomial.rename (fun a => b :: a) s) =
      eval₂ C (contractInput (R := R) (b :: p) side ∘ (fun a => b :: a)) s := by
        rw [MvPolynomial.eval₂_rename]
    _ = eval₂ C
        (MvPolynomial.rename (fun a => b :: a) ∘ contractInput (R := R) p side) s := by
          rw [hfun]
    _ = MvPolynomial.rename (fun a => b :: a)
        (eval₂ C (contractInput (R := R) p side) s) :=
          context_eval₂_rename_output (fun a => b :: a)
            (contractInput (R := R) p side) s

theorem sourceGenerators_contextPrefix (b : Bool) (l r : Tree) (v : SourceIndex)
    (hv : v ≠ .inr .root) :
    sourceGenerators (R := R) (.branch l r) (contextPrefixSource b v) =
      MvPolynomial.rename (fun a => b :: a)
        (sourceGenerators (R := R) (if b then r else l) v) := by
  cases v with
  | inl a =>
      simp [sourceGenerators, contextPrefixSource, MvPolynomial.rename_X]
  | inr q =>
      cases q with
      | root => exact False.elim (hv rfl)
      | leaf a =>
          exact generator_contextPrefix (R := R) b l r (.leaf a) (by simp)
      | forward a =>
          exact generator_contextPrefix (R := R) b l r (.forward a) (by simp)
      | left a =>
          exact generator_contextPrefix (R := R) b l r (.left a) (by simp)
      | right a =>
          exact generator_contextPrefix (R := R) b l r (.right a) (by simp)
      | boolean a =>
          exact generator_contextPrefix (R := R) b l r (.boolean a) (by simp)

theorem contract_generators_input (t : Tree) (p : Address) (side : Bool)
    (a : Address) :
    eval₂ C (sourceGenerators (R := R) (contractAt t p side))
      (contractSource (R := R) p side (.inl a)) =
    eval₂ C (contractInput (R := R) p side)
      (sourceGenerators (R := R) t (.inl a)) := by
  cases h : contractAddressMap p a side <;>
    simp [contractSource, contractInput, sourceGenerators, h]


theorem contract_generators_prefix_from_child (b : Bool) (p : Address)
    (side : Bool) (child sibling targetChild : Tree) (v : SourceIndex)
    (hv : v ≠ .inr .root)
    (ih :
      eval₂ C (sourceGenerators (R := R) targetChild)
          (contractSource (R := R) p side v) =
        eval₂ C (contractInput (R := R) p side)
          (sourceGenerators (R := R) child v)) :
    eval₂ C
        (sourceGenerators (R := R)
          (.branch (if b then sibling else targetChild)
            (if b then targetChild else sibling)))
        (contractSource (R := R) (b :: p) side (contextPrefixSource b v)) =
      eval₂ C (contractInput (R := R) (b :: p) side)
        (sourceGenerators (R := R)
          (.branch (if b then sibling else child) (if b then child else sibling))
          (contextPrefixSource b v)) := by
  have hleft :
      eval₂ C
          (sourceGenerators (R := R)
            (.branch (if b then sibling else targetChild)
              (if b then targetChild else sibling)))
          (contractSource (R := R) (b :: p) side (contextPrefixSource b v)) =
        MvPolynomial.rename (fun a => b :: a)
          (eval₂ C (sourceGenerators (R := R) targetChild)
            (contractSource (R := R) p side v)) := by
    rw [contractSource_prefix]
    rw [MvPolynomial.eval₂_rename]
    cases v with
    | inl a =>
        cases h : contractAddressMap p a side <;>
          simp [contractSource, sourceGenerators, contextPrefixSource, h]
    | inr q =>
        have hq : q ≠ .root := by
          intro h
          exact hv (congrArg (fun q : Port => Sum.inr q) h)
        cases hi : contractPortAt p side q with
        | zero => simp [contractSource, contractPortPoly, hi]
        | positive q' =>
            have hroot := contractPortAt_noRoot p side q hq
            have hgen0 := sourceGenerators_contextPrefix (R := R) b
              (if b then sibling else targetChild)
              (if b then targetChild else sibling) (.inr q')
              (by
                intro h
                have hq' : q' = .root := by injection h
                exact hroot.1 (by rw [hi, hq']))
            have hgen :
                sourceGenerators (R := R)
                    (.branch (if b then sibling else targetChild)
                      (if b then targetChild else sibling))
                    (contextPrefixSource b (.inr q')) =
                  MvPolynomial.rename (fun a => b :: a)
                    (sourceGenerators (R := R) targetChild (.inr q')) := by
              cases b <;> simpa [contextPrefixSource] using hgen0
            simp [contractSource, contractPortPoly, hi, hgen]
        | negative q' =>
            have hroot := contractPortAt_noRoot p side q hq
            have hgen0 := sourceGenerators_contextPrefix (R := R) b
              (if b then sibling else targetChild)
              (if b then targetChild else sibling) (.inr q')
              (by
                intro h
                have hq' : q' = .root := by injection h
                exact hroot.2 (by rw [hi, hq']))
            have hgen :
                sourceGenerators (R := R)
                    (.branch (if b then sibling else targetChild)
                      (if b then targetChild else sibling))
                    (contextPrefixSource b (.inr q')) =
                  MvPolynomial.rename (fun a => b :: a)
                    (sourceGenerators (R := R) targetChild (.inr q')) := by
              cases b <;> simpa [contextPrefixSource] using hgen0
            simp [contractSource, contractPortPoly, hi, hgen]
  have hsource0 :=
    sourceGenerators_contextPrefix (R := R) b
      (if b then sibling else child) (if b then child else sibling) v hv
  have hsource :
      sourceGenerators (R := R)
          (.branch (if b then sibling else child) (if b then child else sibling))
          (contextPrefixSource b v) =
        MvPolynomial.rename (fun a => b :: a)
          (sourceGenerators (R := R) child v) := by
    cases b <;> simpa [contextPrefixSource] using hsource0
  calc
    _ = MvPolynomial.rename (fun a => b :: a)
          (eval₂ C (sourceGenerators (R := R) targetChild)
            (contractSource (R := R) p side v)) := hleft
    _ = MvPolynomial.rename (fun a => b :: a)
          (eval₂ C (contractInput (R := R) p side)
            (sourceGenerators (R := R) child v)) := by rw [ih]
    _ = eval₂ C (contractInput (R := R) (b :: p) side)
          (MvPolynomial.rename (fun a => b :: a)
            (sourceGenerators (R := R) child v)) := by
          rw [contractInput_eval_prefix]
    _ = eval₂ C (contractInput (R := R) (b :: p) side)
          (sourceGenerators (R := R)
            (.branch (if b then sibling else child) (if b then child else sibling))
            (contextPrefixSource b v)) := by rw [hsource]

theorem contractInput_sibling_eval (b c : Bool) (p : Address) (side : Bool)
    (hbc : c ≠ b) (s : MvPolynomial Address R) :
    eval₂ C (contractInput (R := R) (b :: p) side)
        (MvPolynomial.rename (fun a => c :: a) s) =
      MvPolynomial.rename (fun a => c :: a) s := by
  have hfun : contractInput (R := R) (b :: p) side ∘ (fun a => c :: a) =
      fun a => (X (c :: a) : MvPolynomial Address R) := by
    funext a
    simp [contractInput, contractAddressMap, hbc.symm]
  calc
    eval₂ C (contractInput (R := R) (b :: p) side)
        (MvPolynomial.rename (fun a => c :: a) s) =
      eval₂ C (contractInput (R := R) (b :: p) side ∘ (fun a => c :: a)) s := by
        rw [MvPolynomial.eval₂_rename]
    _ = eval₂ C (fun a => (X (c :: a) : MvPolynomial Address R)) s := by rw [hfun]
    _ = MvPolynomial.rename (fun a => c :: a) s := by
      simpa [Function.comp_def] using
        (context_eval₂_rename_output (fun a => c :: a)
          (fun a => (X a : MvPolynomial Address R)) s)

theorem contract_generators_sibling_prefix (b c : Bool) (p : Address)
    (side : Bool) (child sibling targetChild : Tree) (q : Port)
    (hcb : c ≠ b) (hq : q ≠ .root) :
    eval₂ C
        (sourceGenerators (R := R)
          (.branch (if b then sibling else targetChild)
            (if b then targetChild else sibling)))
        (contractSource (R := R) (b :: p) side (.inr (contextPrefixPort c q))) =
      eval₂ C (contractInput (R := R) (b :: p) side)
        (sourceGenerators (R := R)
          (.branch (if b then sibling else child) (if b then child else sibling))
          (.inr (contextPrefixPort c q))) := by
  have htarget := generator_contextPrefix (R := R) c
    (if b then sibling else targetChild) (if b then targetChild else sibling) q hq
  have hsource := generator_contextPrefix (R := R) c
    (if b then sibling else child) (if b then child else sibling) q hq
  have hmap : contractPortAt (b :: p) side (contextPrefixPort c q) =
      .positive (contextPrefixPort c q) := by
    cases q <;> simp [contractPortAt, contextPrefixPort, hcb.symm]
  cases b <;> cases c
  · exact False.elim (hcb rfl)
  · have ht : generator (R := R) (.branch targetChild sibling)
        (contextPrefixPort true q) =
      MvPolynomial.rename (fun a => true :: a) (generator (R := R) sibling q) := by
        simpa using htarget
    have hs : generator (R := R) (.branch child sibling)
        (contextPrefixPort true q) =
      MvPolynomial.rename (fun a => true :: a) (generator (R := R) sibling q) := by
        simpa using hsource
    simp [contractSource, hmap, contractPortPoly, sourceGenerators]
    rw [ht, hs]
    exact (contractInput_sibling_eval false true p side hcb
      (generator (R := R) sibling q)).symm
  · have ht : generator (R := R) (.branch sibling targetChild)
        (contextPrefixPort false q) =
      MvPolynomial.rename (fun a => false :: a) (generator (R := R) sibling q) := by
        simpa using htarget
    have hs : generator (R := R) (.branch sibling child)
        (contextPrefixPort false q) =
      MvPolynomial.rename (fun a => false :: a) (generator (R := R) sibling q) := by
        simpa using hsource
    simp [contractSource, hmap, contractPortPoly, sourceGenerators]
    rw [ht, hs]
    exact (contractInput_sibling_eval true false p side hcb
      (generator (R := R) sibling q)).symm
  · exact False.elim (hcb rfl)


theorem contractAt_subtree (t : Tree) (p : Address) (side : Bool)
    (l r : Tree) (hs : subtree t p = some (.branch l r)) :
    subtree (contractAt t p side) p = some (if side then r else l) := by
  induction p generalizing t with
  | nil =>
      cases t with
      | leaf => simp [subtree] at hs
      | branch l' r' =>
          simp only [subtree, Option.some.injEq] at hs
          cases hs
          simp [contractAt, subtree]
  | cons b p ih =>
      cases t with
      | leaf => simp [subtree] at hs
      | branch a d =>
          cases b with
          | false =>
              have hsub : subtree a p = some (.branch l r) := hs
              simp [contractAt, subtree, ih a hsub]
          | true =>
              have hsub : subtree d p = some (.branch l r) := hs
              simp [contractAt, subtree, ih d hsub]

/-- The topological skeleton at a branch either lies wholly in one child,
or uses both children at the preceding height. -/
theorem ContainsPerfect.branch_decomposition {k : ℕ} {l r : Tree}
    (h : ContainsPerfect (k + 1) (.branch l r)) :
    ContainsPerfect (k + 1) l ∨ ContainsPerfect (k + 1) r ∨
      (ContainsPerfect k l ∧ ContainsPerfect k r) := by
  cases h with
  | fork hl hr => exact Or.inr (Or.inr ⟨hl, hr⟩)
  | left hl => exact Or.inl hl
  | right hr => exact Or.inr (Or.inl hr)

end AndTreeIPS


-- Source module: ContractAncestor

set_option autoImplicit false

namespace AndTreeIPS

open MvPolynomial

variable {R : Type} [Field R]

theorem contractInput_at_ancestor (b : Bool) (p : Address) (side : Bool) :
    contractInput (R := R) (b :: p) side [] = X [] := by
  simp [contractInput, contractAddressMap]

theorem contractInput_at_ancestor_child (b c : Bool) (p : Address) (side : Bool) :
    contractInput (R := R) (b :: p) side [c] = X [c] := by
  cases p <;> cases b <;> cases c <;>
    simp [contractInput, contractAddressMap, pruneAddress]

theorem contract_generators_ancestor_root (l r : Tree) (b : Bool) (p : Address)
    (side : Bool) :
    eval₂ C (sourceGenerators (R := R) (contractAt (.branch l r) (b :: p) side))
        (contractSource (R := R) (b :: p) side (.inr .root)) =
      eval₂ C (contractInput (R := R) (b :: p) side)
        (sourceGenerators (R := R) (.branch l r) (.inr .root)) := by
  simp [contractSource, contractPortAt, contractPortPoly, sourceGenerators, generator,
    contractInput_at_ancestor]

theorem contract_generators_ancestor_leaf (l r : Tree) (b : Bool) (p : Address)
    (side : Bool) :
    eval₂ C (sourceGenerators (R := R) (contractAt (.branch l r) (b :: p) side))
        (contractSource (R := R) (b :: p) side (.inr (.leaf []))) =
      eval₂ C (contractInput (R := R) (b :: p) side)
        (sourceGenerators (R := R) (.branch l r) (.inr (.leaf []))) := by
  cases b <;> simp [contractAt, contractSource, contractPortAt, contractPortPoly,
    sourceGenerators, generator, subtree]

theorem contract_generators_ancestor_forward (l r : Tree) (b : Bool) (p : Address)
    (side : Bool) :
    eval₂ C (sourceGenerators (R := R) (contractAt (.branch l r) (b :: p) side))
        (contractSource (R := R) (b :: p) side (.inr (.forward []))) =
      eval₂ C (contractInput (R := R) (b :: p) side)
        (sourceGenerators (R := R) (.branch l r) (.inr (.forward []))) := by
  cases b <;> simp [contractAt, contractSource, contractPortAt, contractPortPoly,
    sourceGenerators, generator, subtree, contractInput_at_ancestor,
    contractInput_at_ancestor_child]

theorem contract_generators_ancestor_left (l r : Tree) (b : Bool) (p : Address)
    (side : Bool) :
    eval₂ C (sourceGenerators (R := R) (contractAt (.branch l r) (b :: p) side))
        (contractSource (R := R) (b :: p) side (.inr (.left []))) =
      eval₂ C (contractInput (R := R) (b :: p) side)
        (sourceGenerators (R := R) (.branch l r) (.inr (.left []))) := by
  cases b <;> simp [contractAt, contractSource, contractPortAt, contractPortPoly,
    sourceGenerators, generator, subtree, contractInput_at_ancestor,
    contractInput_at_ancestor_child]

theorem contract_generators_ancestor_right (l r : Tree) (b : Bool) (p : Address)
    (side : Bool) :
    eval₂ C (sourceGenerators (R := R) (contractAt (.branch l r) (b :: p) side))
        (contractSource (R := R) (b :: p) side (.inr (.right []))) =
      eval₂ C (contractInput (R := R) (b :: p) side)
        (sourceGenerators (R := R) (.branch l r) (.inr (.right []))) := by
  cases b <;> simp [contractAt, contractSource, contractPortAt, contractPortPoly,
    sourceGenerators, generator, subtree, contractInput_at_ancestor,
    contractInput_at_ancestor_child]

theorem contract_generators_ancestor_boolean (l r : Tree) (b : Bool) (p : Address)
    (side : Bool) :
    eval₂ C (sourceGenerators (R := R) (contractAt (.branch l r) (b :: p) side))
        (contractSource (R := R) (b :: p) side (.inr (.boolean []))) =
      eval₂ C (contractInput (R := R) (b :: p) side)
        (sourceGenerators (R := R) (.branch l r) (.inr (.boolean []))) := by
  cases b <;> simp [contractAt, contractSource, contractPortAt, contractPortPoly,
    sourceGenerators, generator, subtree, contractInput_at_ancestor]

end AndTreeIPS


-- Source module: PruneTrace

set_option autoImplicit false

namespace AndTreeIPS

/-- One pruning step discards a branch at any depth and contracts its parent. -/
inductive PruneStep : Tree → Tree → Prop where
  | rootLeft (l r : Tree) : PruneStep (.branch l r) l
  | rootRight (l r : Tree) : PruneStep (.branch l r) r
  | inLeft {l l' r : Tree} : PruneStep l l' → PruneStep (.branch l r) (.branch l' r)
  | inRight {l r r' : Tree} : PruneStep r r' → PruneStep (.branch l r) (.branch l r')

/-- Every structural pruning step identifies an address and a side for any
    contraction operation with the expected recursive equations. -/
theorem PruneStep.address_witness
    (contract : Tree → Address → Bool → Tree)
    (hroot : ∀ l r side, contract (.branch l r) [] side = if side then r else l)
    (hleft : ∀ l r p side, contract (.branch l r) (false :: p) side =
      .branch (contract l p side) r)
    (hright : ∀ l r p side, contract (.branch l r) (true :: p) side =
      .branch l (contract r p side))
    {a b : Tree} (step : PruneStep a b) :
    ∃ (p : Address) (side : Bool) (l r : Tree),
      subtree a p = some (.branch l r) ∧ contract a p side = b := by
  induction step with
  | rootLeft l r => exact ⟨[], false, l, r, rfl, by simpa using hroot l r false⟩
  | rootRight l r => exact ⟨[], true, l, r, rfl, by simpa using hroot l r true⟩
  | @inLeft l l' r h ih =>
      obtain ⟨p, side, ll, rr, hsub, hcontract⟩ := ih
      refine ⟨false :: p, side, ll, rr, ?_, ?_⟩
      · simpa [subtree] using hsub
      · simpa [hcontract] using hleft l r p side
  | @inRight l r r' h ih =>
      obtain ⟨p, side, ll, rr, hsub, hcontract⟩ := ih
      refine ⟨true :: p, side, ll, rr, ?_, ?_⟩
      · simpa [subtree] using hsub
      · simpa [hcontract] using hright l r p side

/-- Reflexive transitive closure of pruning. -/
inductive PruneTrace : Tree → Tree → Prop where
  | refl (t : Tree) : PruneTrace t t
  | step {t u v : Tree} : PruneStep t u → PruneTrace u v → PruneTrace t v

theorem PruneTrace.trans {a b c : Tree} (ab : PruneTrace a b) (bc : PruneTrace b c) :
    PruneTrace a c := by
  induction ab with
  | refl => exact bc
  | step hs ht ih => exact PruneTrace.step hs (ih bc)

theorem PruneTrace.inLeft {a b : Tree} (ab : PruneTrace a b) (r : Tree) :
    PruneTrace (.branch a r) (.branch b r) := by
  induction ab with
  | refl => exact PruneTrace.refl _
  | step hs ht ih => exact PruneTrace.step (PruneStep.inLeft hs) ih

theorem PruneTrace.inRight (l : Tree) {a b : Tree} (ab : PruneTrace a b) :
    PruneTrace (.branch l a) (.branch l b) := by
  induction ab with
  | refl => exact PruneTrace.refl _
  | step hs ht ih => exact PruneTrace.step (PruneStep.inRight hs) ih

theorem pruneTrace_leaf (t : Tree) : PruneTrace t .leaf := by
  induction t with
  | leaf => exact PruneTrace.refl _
  | branch l r ihl ihr => exact PruneTrace.step (PruneStep.rootLeft l r) ihl

/-- Every complete topological skeleton can be obtained by finitely many
    one-sided contractions at arbitrary depths. -/
theorem ContainsPerfect.pruneTrace {k : ℕ} {t : Tree} (h : ContainsPerfect k t) :
    PruneTrace t (ExampleTrees.perfectTree k) := by
  induction h with
  | zero t => exact pruneTrace_leaf t
  | left h ih => exact PruneTrace.step (PruneStep.rootLeft _ _) ih
  | right h ih => exact PruneTrace.step (PruneStep.rootRight _ _) ih
  | @fork k l r hl hr ihl ihr =>
      have hleft := PruneTrace.inLeft ihl r
      have hright := PruneTrace.inRight (ExampleTrees.perfectTree k) ihr
      simpa [ExampleTrees.perfectTree] using hleft.trans hright

theorem strahler_skeleton_pruneTrace (t : Tree) :
    PruneTrace t (ExampleTrees.perfectTree (strahler t - 1)) :=
  (containsPerfect_maximal t).pruneTrace

/-- If each individual pruning step transports certificates without raising
    degree, so does every finite pruning trace. -/
theorem PruneTrace.transport {R : Type} [CommRing R]
    (oneStep : ∀ {a b : Tree}, PruneStep a b →
      ∀ c : MvPolynomial SourceIndex R, isCertificate a c →
        ∃ c' : MvPolynomial SourceIndex R,
          isCertificate b c' ∧ c'.totalDegree ≤ c.totalDegree)
    {t u : Tree} (path : PruneTrace t u) (c : MvPolynomial SourceIndex R)
    (hc : isCertificate t c) :
    ∃ c' : MvPolynomial SourceIndex R,
      isCertificate u c' ∧ c'.totalDegree ≤ c.totalDegree := by
  induction path generalizing c with
  | refl => exact ⟨c, hc, le_rfl⟩
  | step hstep hpath ih =>
      obtain ⟨c', hc', hdeg'⟩ := oneStep hstep c hc
      obtain ⟨c'', hc'', hdeg''⟩ := ih c' hc'
      exact ⟨c'', hc'', hdeg''.trans hdeg'⟩

/-- Assembly of the general exact-degree statement from its two remaining
    obligations: per-step certificate transport and perfect-tree lower bounds. -/
theorem exact_of_prune_and_perfect_lower {R : Type} [Field R]
    (oneStep : ∀ {a b : Tree}, PruneStep a b →
      ∀ c : MvPolynomial SourceIndex R, isCertificate a c →
        ∃ c' : MvPolynomial SourceIndex R,
          isCertificate b c' ∧ c'.totalDegree ≤ c.totalDegree)
    (perfectLower : ∀ (k : ℕ) (c : MvPolynomial SourceIndex R),
      isCertificate (ExampleTrees.perfectTree k) c → k + 1 ≤ c.totalDegree)
    (t : Tree) : exactStrahlerDegree (R := R) t := by
  constructor
  · exact upper_general_certificate_bound t
  · intro c hc
    obtain ⟨c', hc', hdeg⟩ :=
      (strahler_skeleton_pruneTrace t).transport oneStep c hc
    have hlower := perfectLower (strahler t - 1) c' hc'
    have hpos := strahler_pos t
    omega

end AndTreeIPS


-- Source module: LowerPerfect

set_option autoImplicit false

namespace AndTreeIPS

open MvPolynomial

variable {R : Type} [Field R]

/-- The complete binary tree of height `h`, with leaves at distance `h` from the root. -/
def perfectTree : ℕ → Tree
  | 0 => .leaf
  | h + 1 => .branch (perfectTree h) (perfectTree h)

/-- Any address of depth strictly less than `h` reaches a branch in the
complete tree of height `h`. -/
theorem subtree_perfectTree_branch_of_lt (h : ℕ) (p : Address)
    (hp : p.length < h) :
    ∃ l r, subtree (perfectTree h) p = some (.branch l r) := by
  induction p generalizing h with
  | nil =>
      cases h with
      | zero => omega
      | succ h => exact ⟨perfectTree h, perfectTree h, by simp [perfectTree, subtree]⟩
  | cons b p ih =>
      cases h with
      | zero => simp at hp
      | succ h =>
          have hp' : p.length < h := by simpa using (Nat.lt_of_succ_lt_succ hp)
          cases b <;> simpa [perfectTree, subtree] using ih h hp'

/-- An address at depth exactly `h` reaches a leaf. -/
theorem subtree_perfectTree_leaf_of_eq (h : ℕ) (p : Address)
    (hp : p.length = h) :
    subtree (perfectTree h) p = some .leaf := by
  induction h generalizing p with
  | zero =>
      cases p with
      | nil => rfl
      | cons b p => simp at hp
  | succ h ih =>
      cases p with
      | nil => simp at hp
      | cons b p =>
          have hp' : p.length = h := by simpa using hp
          cases b <;> simpa [perfectTree, subtree] using ih p hp'

/-- Addresses longer than the tree height do not name a subtree. -/
theorem subtree_perfectTree_none_of_gt (h : ℕ) (p : Address)
    (hp : h < p.length) :
    subtree (perfectTree h) p = none := by
  induction p generalizing h with
  | nil => simp at hp
  | cons b p ih =>
      cases h with
      | zero => simp [perfectTree, subtree]
      | succ h =>
          have hp' : h < p.length := by simpa using hp
          cases b <;> simpa [perfectTree, subtree] using ih h hp'

/-- A complete binary tree of height `h` has Strahler number `h + 1`. -/
theorem strahler_perfectTree (h : ℕ) : strahler (perfectTree h) = h + 1 := by
  induction h with
  | zero => rfl
  | succ h ih =>
      rw [perfectTree, strahler, if_pos (by rw [ih])]
      omega

/-- The field-valued indicator of a Boolean value. -/
def boolValue (b : Bool) : R := if b then 1 else 0

/-- A product of Boolean indicators is one exactly when every factor is one.
This lets subtree products encode conjunctions over arbitrary fields. -/
theorem boolValue_prod_eq_one_iff {α : Type} [DecidableEq α] (s : Finset α) (b : α → Bool) :
    (∏ i ∈ s, boolValue (R := R) (b i)) = 1 ↔ ∀ i ∈ s, b i = true := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      cases hb : b a with
      | false => simp [boolValue, hb]
      | true =>
          simp only [boolValue, if_true, one_mul]
          simpa [boolValue, Finset.mem_insert, hb] using ih

/-- Expand evaluation of an arbitrary source polynomial into coefficient-weighted
monomials, exposing every nonlinear exponent for subsequent factor counting. -/
theorem eval₂_eq_sum_support_monomials
    {S : Type} [CommSemiring S] (f : R →+* S) (g : SourceIndex → S)
    (p : MvPolynomial SourceIndex R) :
    MvPolynomial.eval₂ f g p =
      ∑ m ∈ p.support,
        f (MvPolynomial.coeff m p) *
          (m.prod fun x e => g x ^ e) := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial]

/-- Flip one coordinate of a Boolean cube point. -/
def cubeFlip {α : Type} [DecidableEq α] (i : α) (x : α → Bool) : α → Bool :=
  Function.update x i (!x i)

/-- Alternating-sign weight on a Boolean cube. -/
def cubeSign {α : Type} [Fintype α] [DecidableEq α] (x : α → Bool) : R :=
  ∏ i, if x i then 1 else -1

theorem cubeFlip_involutive {α : Type} [DecidableEq α] (i : α) (x : α → Bool) :
    cubeFlip i (cubeFlip i x) = x := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [cubeFlip]
  · simp [cubeFlip, hj]

theorem cubeFlip_ne_self {α : Type} [DecidableEq α] (i : α) (x : α → Bool) :
    cubeFlip i x ≠ x := by
  intro h
  have hi := congrFun h i
  simp [cubeFlip] at hi

theorem cubeSign_flip {α : Type} [Fintype α] [DecidableEq α]
    (i : α) (x : α → Bool) :
    cubeSign (R := R) (cubeFlip i x) = - cubeSign (R := R) x := by
  classical
  unfold cubeSign
  rw [← Finset.insert_erase (Finset.mem_univ i)]
  rw [Finset.prod_insert (Finset.notMem_erase _ _),
      Finset.prod_insert (Finset.notMem_erase _ _)]
  have hrest :
      (∏ j ∈ Finset.univ.erase i, if cubeFlip i x j then (1 : R) else -1) =
      ∏ j ∈ Finset.univ.erase i, if x j then 1 else -1 := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [cubeFlip, hji]
  rw [hrest]
  by_cases hi : x i
  · simp [cubeFlip, hi]
  · simp [cubeFlip, hi]

/-- The Boolean-cube alternating sum vanishes when its summand is invariant
under flipping any fixed coordinate. The proof pairs cube points by that flip,
so it works in every characteristic. -/
theorem cube_alt_sum_eq_zero_of_flip_invariant
    {α : Type} [Fintype α] [DecidableEq α] (i : α)
    (h : (α → Bool) → R)
    (hinv : ∀ x, h (cubeFlip i x) = h x) :
    (∑ x : α → Bool, cubeSign (R := R) x * h x) = 0 := by
  classical
  refine Finset.sum_ninvolution (s := Finset.univ)
    (g := fun x => cubeFlip i x) ?_ ?_ ?_ ?_
  · intro x
    rw [cubeSign_flip]
    rw [hinv]
    ring
  · intro x hx
    exact cubeFlip_ne_self i x
  · intro x
    simp
  · exact cubeFlip_involutive i

/-- A product of Boolean indicators omitting a coordinate has zero alternating
sum: the omitted coordinate pairs equal terms with opposite signs. -/
theorem boolValue_prod_alt_sum_eq_zero_of_not_mem
    {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) (i : α)
    (hi : i ∉ s) :
    (∑ x : α → Bool,
      cubeSign (R := R) x * ∏ j ∈ s, boolValue (R := R) (x j)) = 0 := by
  apply cube_alt_sum_eq_zero_of_flip_invariant (R := R) i
  intro x
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j ≠ i := by
    intro h
    exact hi (h ▸ hj)
  simp [cubeFlip, hji]

/-- If fewer factors than blocks are available, a factor-to-optional-block
assignment leaves at least one block uncovered. Repeated factors may cover
the same block; the image-cardinality argument accounts for that. -/
theorem exists_uncovered_block_of_card_lt
    {α β : Type} [DecidableEq α] [DecidableEq β]
    (factors : Finset α) (blocks : Finset β) (covers : α → Option β)
    (hcard : factors.card < blocks.card) :
    ∃ b ∈ blocks, ∀ f ∈ factors, covers f ≠ some b := by
  classical
  by_contra h
  push_neg at h
  let covered := factors.image covers
  have hsub : blocks.image (fun b => some b) ⊆ covered := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    rcases h b hb with ⟨f, hf, hcover⟩
    exact Finset.mem_image.mpr ⟨f, hf, hcover⟩
  have hinj : Set.InjOn (fun b : β => some b) blocks := by
    intro a ha b hb hab
    exact Option.some.inj hab
  have hblockscard : (blocks.image (fun b => some b)).card = blocks.card :=
    Finset.card_image_of_injOn hinj
  have hcoveredcard : covered.card ≤ factors.card := Finset.card_image_le
  have hle : blocks.card ≤ covered.card := by
    rw [← hblockscard]
    exact Finset.card_le_card hsub
  omega

/-- If every factor depends only on its assigned block, disjoint blocks and an
uncovered nonempty block give a missing coordinate for the whole factor
product. Its alternating sum therefore vanishes. -/
theorem factor_product_alt_sum_eq_zero_of_uncovered_block
    {α β κ : Type} [Fintype α] [DecidableEq α] [DecidableEq β] [DecidableEq κ]
    (factors : Finset κ) (blocks : Finset β) (covers : κ → Option β)
    (coords : β → Finset α) (b : β) (i : α)
    (hb : b ∈ blocks) (hi : i ∈ coords b)
    (huncovered : ∀ f ∈ factors, covers f ≠ some b)
    (hcover_mem : ∀ f ∈ factors, ∀ b', covers f = some b' → b' ∈ blocks)
    (hdisjoint : ∀ b' ∈ blocks, b' ≠ b → Disjoint (coords b') (coords b))
    (value : κ → (α → Bool) → R)
    (hvalue : ∀ f x b', covers f = some b' → i ∉ coords b' →
      value f (cubeFlip i x) = value f x)
    (hconstant : ∀ f x, covers f = none →
      value f (cubeFlip i x) = value f x) :
    (∑ x : α → Bool,
      cubeSign (R := R) x * ∏ f ∈ factors, value f x) = 0 := by
  apply cube_alt_sum_eq_zero_of_flip_invariant (R := R) i
  intro x
  apply Finset.prod_congr rfl
  intro f hf
  cases hc : covers f with
  | none => exact hconstant f x hc
  | some b' =>
      have hb' : b' ∈ blocks := hcover_mem f hf b' hc
      have hneq : b' ≠ b := by
        intro heq
        subst b'
        exact huncovered f hf hc
      have hcoord : i ∉ coords b' := by
        intro hmem
        exact (Finset.disjoint_left.mp (hdisjoint b' hb' hneq)) hmem hi
      exact hvalue f x b' hc hcoord



/-- Leaves of a complete tree are indexed by bit strings of length `h`. -/
abbrev PerfectLeaf (h : ℕ) := Fin h → Bool

/-- Expand Finsupp exponents into an occurrence list; duplicate variables are
retained as separate list entries. -/
noncomputable def sourceExponentList (e : SourceIndex →₀ ℕ) : List SourceIndex :=
  e.support.toList.flatMap (fun v => List.replicate (e v) v)

theorem sourceExponentList_length (e : SourceIndex →₀ ℕ) :
    (sourceExponentList e).length = e.sum (fun _ k => k) := by
  simpa only [sourceExponentList, List.length_flatMap, List.length_replicate,
    Finsupp.sum] using Finset.sum_map_toList e.support (fun v => e v)

theorem sourceExponentList_mem (e : SourceIndex →₀ ℕ) {v : SourceIndex}
    (hv : v ∈ e.support) : v ∈ sourceExponentList e :=
  List.mem_flatMap.mpr ⟨v, Finset.mem_toList.mpr hv,
    List.mem_replicate.mpr ⟨Finsupp.mem_support_iff.mp hv, rfl⟩⟩

theorem sourceExponentList_prod {M : Type*} [CommMonoid M]
    (e : SourceIndex →₀ ℕ) (f : SourceIndex → M) :
    ((sourceExponentList e).map f).prod =
      e.prod (fun v k => f v ^ k) := by
  rw [sourceExponentList, List.map_flatMap, List.flatMap_def, List.prod_flatten]
  simp only [List.map_replicate, List.map_map, Function.comp_apply,
    List.prod_replicate, Finset.prod_map_toList, Finsupp.prod]

theorem sourceExponentList_split_of_mem (e : SourceIndex →₀ ℕ)
    {v : SourceIndex} (hv : v ∈ e.support) :
    ∃ before after, sourceExponentList e = before ++ v :: after :=
  List.mem_iff_append.mp (sourceExponentList_mem e hv)

theorem list_map_prod_split {M : Type*} [CommMonoid M]
    (before after : List SourceIndex) (v : SourceIndex)
    (f : SourceIndex → M) :
    ((before ++ v :: after).map f).prod =
      f v * ((before ++ after).map f).prod := by
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  ac_rfl

theorem sourceExponentList_mem_support (e : SourceIndex →₀ ℕ)
    {v : SourceIndex} (hv : v ∈ sourceExponentList e) : v ∈ e.support := by
  rw [sourceExponentList] at hv
  rcases List.mem_flatMap.mp hv with ⟨w, hw, hrep⟩
  have hvw : w = v := (List.mem_replicate.mp hrep).2.symm
  subst v
  exact Finset.mem_toList.mp hw


/-- The sibling subtree at the `i`th step on the path to a fixed leaf. -/
def addressSiblingBlock (h : ℕ) (ell : Fin h → Bool) (i : Fin h) :
    Finset (Fin h → Bool) :=
  Finset.univ.filter fun a =>
    (∀ j : Fin h, j.val < i.val → a j = ell j) ∧ a i ≠ ell i

/-- Every sibling block contains the leaf obtained by flipping its split bit. -/
theorem addressSiblingBlock_nonempty (h : ℕ) (ell : Fin h → Bool) (i : Fin h) :
    ∃ a, a ∈ addressSiblingBlock h ell i := by
  classical
  refine ⟨cubeFlip i ell, ?_⟩
  simp only [addressSiblingBlock, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro j hj
    have hji : j ≠ i := by
      intro heq
      subst j
      omega
    simp [cubeFlip, hji]
  · simp [cubeFlip]

/-- Sibling blocks at different depths on a path are pairwise disjoint. -/
theorem addressSiblingBlock_disjoint {h : ℕ} (ell : Fin h → Bool)
    {i k : Fin h} (hik : i ≠ k) :
    Disjoint (addressSiblingBlock h ell i) (addressSiblingBlock h ell k) := by
  classical
  apply Finset.disjoint_left.mpr
  intro a ha hk
  simp only [addressSiblingBlock, Finset.mem_filter, Finset.mem_univ, true_and] at ha hk
  rcases lt_or_gt_of_ne hik with hik' | hki'
  · exact ha.2 (hk.1 i hik')
  · exact hk.2 (ha.1 k hki')

/-- The leaves below an address prefix of length `k` in a complete tree of
height `h` (`k ≤ h`). -/
def perfectPrefixCylinder (h k : ℕ) (hk : k ≤ h) (p : Fin k → Bool) :
    Finset (Fin h → Bool) :=
  Finset.univ.filter fun a =>
    ∀ j : Fin k, a ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ = p j

/-- A prefix cylinder not containing the distinguished leaf has a differing
prefix coordinate. -/
theorem exists_prefix_mismatch_of_not_mem_cylinder
    (h k : ℕ) (hk : k ≤ h) (ell : Fin h → Bool) (p : Fin k → Bool)
    (hell : ell ∉ perfectPrefixCylinder h k hk p) :
    ∃ j : Fin k, p j ≠ ell ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ := by
  classical
  by_contra hn
  push_neg at hn
  have heq : ∀ j : Fin k, ell ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ = p j :=
    fun j => (hn j).symm
  have hmem : ell ∈ perfectPrefixCylinder h k hk p := by
    simp [perfectPrefixCylinder, heq]
  exact hell hmem

/-- If a prefix first differs from the distinguished leaf at coordinate `i`,
its entire cylinder lies in that leaf's `i`th sibling block. -/
theorem prefixCylinder_subset_addressSiblingBlock
    (h k : ℕ) (hk : k ≤ h) (ell : Fin h → Bool) (p : Fin k → Bool)
    (i : Fin k)
    (hfirst : ∀ j : Fin h, (hj : j.val < i.val) →
      p ⟨j.val, Nat.lt_trans hj i.isLt⟩ = ell j)
    (hdiff : p i ≠ ell ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) :
    perfectPrefixCylinder h k hk p ⊆
      addressSiblingBlock h ell ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ := by
  classical
  intro a ha
  simp only [perfectPrefixCylinder, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  simp only [addressSiblingBlock, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro j hj
    have hjk : j.val < k := by omega
    have hprefix := ha ⟨j.val, hjk⟩
    have hpell := hfirst j hj
    exact hprefix.trans hpell
  · have hprefix := ha i
    intro heq
    exact hdiff (hprefix.symm.trans heq)

/-- The first mismatch of a prefix missing the distinguished leaf is its
least differing coordinate; every earlier prefix bit agrees with that leaf. -/
theorem exists_first_prefix_mismatch_of_not_mem_cylinder
    (h k : ℕ) (hk : k ≤ h) (ell : Fin h → Bool) (p : Fin k → Bool)
    (hell : ell ∉ perfectPrefixCylinder h k hk p) :
    ∃ i : Fin k,
      p i ≠ ell ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ ∧
      ∀ j : Fin k, j < i →
        p j = ell ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ := by
  classical
  let mismatches : Finset (Fin k) :=
    Finset.univ.filter fun j =>
      p j ≠ ell ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩
  have hne : mismatches.Nonempty := by
    obtain ⟨j, hj⟩ := exists_prefix_mismatch_of_not_mem_cylinder h k hk ell p hell
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let i := mismatches.min' hne
  have himem : i ∈ mismatches := Finset.min'_mem mismatches hne
  refine ⟨i, ?_, ?_⟩
  · exact (Finset.mem_filter.mp himem).2
  · intro j hji
    by_contra hneq
    have hjmem : j ∈ mismatches := by
      simp [mismatches, hneq]
    have hmin : i ≤ j := Finset.min'_le mismatches j hjmem
    exact (not_le_of_gt hji) hmin

/-- Every prefix cylinder avoiding a distinguished leaf is contained in the
unique sibling block determined by its first differing bit. -/
theorem prefixCylinder_subset_some_addressSiblingBlock
    (h k : ℕ) (hk : k ≤ h) (ell : Fin h → Bool) (p : Fin k → Bool)
    (hell : ell ∉ perfectPrefixCylinder h k hk p) :
    ∃ i : Fin h,
      perfectPrefixCylinder h k hk p ⊆ addressSiblingBlock h ell i := by
  obtain ⟨i, hdiff, hbefore⟩ :=
    exists_first_prefix_mismatch_of_not_mem_cylinder h k hk ell p hell
  let i' : Fin h := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩
  refine ⟨i', ?_⟩
  apply prefixCylinder_subset_addressSiblingBlock h k hk ell p i
  · intro j hj
    have hjk : j.val < k := lt_trans hj i.isLt
    let j' : Fin k := ⟨j.val, hjk⟩
    have hji : j' < i := Fin.mk_lt_mk.mpr hj
    have heq := hbefore j' hji
    simpa [i', j'] using heq
  · simpa [i'] using hdiff

/-- Every prefix cylinder has at least one complete leaf extension. -/
theorem perfectPrefixCylinder_nonempty (h k : ℕ) (hk : k ≤ h)
    (p : Fin k → Bool) :
    (perfectPrefixCylinder h k hk p).Nonempty := by
  classical
  refine ⟨fun j => if hj : j.val < k then p ⟨j.val, hj⟩ else false, ?_⟩
  simp [perfectPrefixCylinder]

/-- A prefix cylinder avoiding `ell` lies in exactly one of its sibling blocks:
existence is given by its first differing bit, uniqueness by disjointness. -/
theorem existsUnique_prefixCylinder_addressSiblingBlock
    (h k : ℕ) (hk : k ≤ h) (ell : Fin h → Bool) (p : Fin k → Bool)
    (hell : ell ∉ perfectPrefixCylinder h k hk p) :
    ∃! i : Fin h,
      perfectPrefixCylinder h k hk p ⊆ addressSiblingBlock h ell i := by
  obtain ⟨i, hi⟩ := prefixCylinder_subset_some_addressSiblingBlock h k hk ell p hell
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hne
  have hd := addressSiblingBlock_disjoint ell hne
  obtain ⟨a, ha⟩ := perfectPrefixCylinder_nonempty h k hk p
  exact (Finset.disjoint_left.mp hd) (hj ha) (hi ha)

/-- On Boolean assignments, an input subtree containing `ell` annihilates the
leaf-unit factor `1 - z_ell`; this is the surviving-monomial exclusion needed
before assigning that subtree to a sibling block. -/
theorem prefixFactor_mul_leafUnit_eq_zero_of_mem
    (h k : ℕ) (hk : k ≤ h) (ell : Fin h → Bool) (p : Fin k → Bool)
    (hmem : ell ∈ perfectPrefixCylinder h k hk p) (x : (Fin h → Bool) → Bool) :
    (∏ a ∈ perfectPrefixCylinder h k hk p, boolValue (R := R) (x a)) *
      (1 - boolValue (R := R) (x ell)) = 0 := by
  classical
  by_cases hx : x ell = true
  · simp [boolValue, hx]
  · have hzero :
        (∏ a ∈ perfectPrefixCylinder h k hk p, boolValue (R := R) (x a)) = 0 :=
      Finset.prod_eq_zero hmem (by simp [boolValue, hx])
    simpa [boolValue, hx] using hzero

/-- The product of all leaf-indicators, i.e. the root variable after Boolean
substitution. -/
def cubeRootMask {α : Type} [Fintype α] [DecidableEq α] (x : α → Bool) : R :=
  ∏ i, boolValue (R := R) (x i)

/-- The root mask is the indicator of the all-true cube point. -/
theorem cubeRootMask_eq_ite_allTrue {α : Type} [Fintype α] [DecidableEq α]
    (x : α → Bool) :
    cubeRootMask (R := R) x = if x = (fun _ => true) then 1 else 0 := by
  classical
  by_cases hx : x = (fun _ => true)
  · subst x
    simp [cubeRootMask, boolValue]
  · have hnot : ¬ ∀ i, x i = true := by
      intro hall
      apply hx
      funext i
      exact hall i
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    have hfalse : x i = false := Bool.eq_false_of_not_eq_true hi
    unfold cubeRootMask
    have hzero : boolValue (R := R) (x i) = 0 := by
      simp [boolValue, hfalse]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero]
    simp [hx]

/-- Full mixed difference on the Boolean cube. -/
def cubeMixedDifference {α : Type} [Fintype α] [DecidableEq α]
    (f : (α → Bool) → R) : R :=
  ∑ x : α → Bool, cubeSign (R := R) x * f x

/-- The dual functional subtracts full mixed difference from the all-true
evaluation. -/
def cubeDual {α : Type} [Fintype α] [DecidableEq α]
    (f : (α → Bool) → R) : R :=
  f (fun _ => true) - cubeMixedDifference (R := R) f
/-- Pulling a scalar coefficient outside the cube dual is valid over every
commutative ring. -/
theorem cubeDual_smul (a : R) {α : Type} [Fintype α] [DecidableEq α]
    (f : (α → Bool) → R) :
    cubeDual (R := R) (fun x => a * f x) = a * cubeDual (R := R) f := by
  simp only [cubeDual, cubeMixedDifference]
  have hsum :
      (∑ x : α → Bool, cubeSign (R := R) x * (a * f x)) =
        a * ∑ x : α → Bool, cubeSign (R := R) x * f x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  rw [hsum]
  ring
/-- A factor product with an uncovered sibling block is annihilated by the
cube dual as soon as one leaf-unit factor makes its all-true value zero. -/
theorem cubeDual_factor_product_eq_zero_of_uncovered_block
    {α β κ : Type} [Fintype α] [DecidableEq α] [DecidableEq β] [DecidableEq κ]
    (factors : Finset κ) (blocks : Finset β) (covers : κ → Option β)
    (coords : β → Finset α) (b : β) (i : α)
    (hb : b ∈ blocks) (hi : i ∈ coords b)
    (huncovered : ∀ f ∈ factors, covers f ≠ some b)
    (hcover_mem : ∀ f ∈ factors, ∀ b', covers f = some b' → b' ∈ blocks)
    (hdisjoint : ∀ b' ∈ blocks, b' ≠ b → Disjoint (coords b') (coords b))
    (value : κ → (α → Bool) → R)
    (hvalue : ∀ f x b', covers f = some b' → i ∉ coords b' →
      value f (cubeFlip i x) = value f x)
    (hconstant : ∀ f x, covers f = none →
      value f (cubeFlip i x) = value f x)
    (htop : ∏ f ∈ factors, value f (fun _ => true) = 0) :
    cubeDual (R := R) (fun x => ∏ f ∈ factors, value f x) = 0 := by
  have hsum := factor_product_alt_sum_eq_zero_of_uncovered_block
    (R := R) factors blocks covers coords b i hb hi huncovered hcover_mem
    hdisjoint value hvalue hconstant
  simp [cubeDual, cubeMixedDifference, htop, hsum]

/-- Occurrence-indexed factors (so repeated nonlinear powers count repeatedly)
with fewer occurrences than disjoint blocks have zero cube-dual when their
top value vanishes. -/
theorem cubeDual_occurrence_product_eq_zero_of_card_lt
    {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (n : ℕ) (blocks : Finset β) (covers : Fin n → Option β)
    (coords : β → Finset α)
    (hblocks : ∀ b ∈ blocks, (coords b).Nonempty)
    (hcard : n < blocks.card)
    (hcover_mem : ∀ f : Fin n, ∀ b', covers f = some b' → b' ∈ blocks)
    (hdisjoint : ∀ b' ∈ blocks, ∀ b ∈ blocks, b' ≠ b →
      Disjoint (coords b') (coords b))
    (value : Fin n → (α → Bool) → R)
    (hvalue : ∀ f x b' i, covers f = some b' → i ∉ coords b' →
      value f (cubeFlip i x) = value f x)
    (hconstant : ∀ f x i, covers f = none →
      value f (cubeFlip i x) = value f x)
    (htop : ∏ f : Fin n, value f (fun _ => true) = 0) :
    cubeDual (R := R) (fun x => ∏ f : Fin n, value f x) = 0 := by
  classical
  obtain ⟨b, hb, huncovered⟩ :=
    exists_uncovered_block_of_card_lt (factors := Finset.univ)
      (blocks := blocks) covers (by simpa using hcard)
  obtain ⟨i, hi⟩ := hblocks b hb
  exact cubeDual_factor_product_eq_zero_of_uncovered_block
    (factors := Finset.univ) blocks covers coords b i hb hi huncovered
    (fun f _ b' hc => hcover_mem f b' hc)
    (fun b' hb' hne => hdisjoint b' hb' b hb hne)
    value (fun f x b' hc hci => hvalue f x b' i hc hci)
      (fun f x hc => hconstant f x i hc) (by simpa using htop)

/-- A distinguished factor may depend on one fixed coordinate, provided it is
invariant on every coordinate of every potential uncovered block. This permits
one removed leaf-unit occurrence to remain outside the block-count argument. -/
theorem cubeDual_special_mul_occurrence_product_eq_zero_of_card_lt
    {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (n : ℕ) (blocks : Finset β) (covers : Fin n → Option β)
    (coords : β → Finset α)
    (hblocks : ∀ b ∈ blocks, (coords b).Nonempty)
    (hcard : n < blocks.card)
    (hcover_mem : ∀ f : Fin n, ∀ b', covers f = some b' → b' ∈ blocks)
    (hdisjoint : ∀ b' ∈ blocks, ∀ b ∈ blocks, b' ≠ b →
      Disjoint (coords b') (coords b))
    (value : Fin n → (α → Bool) → R)
    (hvalue : ∀ f x b' i, covers f = some b' → i ∉ coords b' →
      value f (cubeFlip i x) = value f x)
    (hconstant : ∀ f x, covers f = none →
      ∀ b ∈ blocks, ∀ i ∈ coords b, value f (cubeFlip i x) = value f x)
    (special : (α → Bool) → R)
    (hspecial : ∀ b ∈ blocks, ∀ i ∈ coords b, ∀ x,
      special (cubeFlip i x) = special x)
    (htop : special (fun _ => true) * ∏ f : Fin n, value f (fun _ => true) = 0) :
    cubeDual (R := R) (fun x => special x * ∏ f : Fin n, value f x) = 0 := by
  classical
  obtain ⟨b, hb, huncovered⟩ :=
    exists_uncovered_block_of_card_lt (factors := Finset.univ)
      (blocks := blocks) covers (by simpa using hcard)
  obtain ⟨i, hi⟩ := hblocks b hb
  have hprod : ∀ x, (∏ f : Fin n, value f (cubeFlip i x)) =
      ∏ f : Fin n, value f x := by
    intro x
    apply Finset.prod_congr rfl
    intro f _
    cases hc : covers f with
    | none => exact hconstant f x hc b hb i hi
    | some b' =>
        have hb' := hcover_mem f b' hc
        have hneq : b' ≠ b := by
          intro heq
          subst b'
          exact huncovered f (Finset.mem_univ _) hc
        have hcoord : i ∉ coords b' := by
          intro himem
          exact (Finset.disjoint_left.mp (hdisjoint b' hb' b hb hneq)) himem hi
        exact hvalue f x b' i hc hcoord
  have hflip : ∀ x,
      (fun y => special y * ∏ f : Fin n, value f y) (cubeFlip i x) =
        (fun y => special y * ∏ f : Fin n, value f y) x := by
    intro x
    simp only [hprod x, hspecial b hb i hi x]
  have hsum := cube_alt_sum_eq_zero_of_flip_invariant (R := R) i
    (fun x => special x * ∏ f : Fin n, value f x) hflip
  have hmixed :
      cubeMixedDifference (R := R)
          (fun x => special x * ∏ f : Fin n, value f x) = 0 := by
    rw [cubeMixedDifference]
    exact hsum
  rw [cubeDual, hmixed]
  simp [htop]

/-- A distinguished leaf unit is invariant under flipping any coordinate in a
sibling block. Thus removing one occurrence of it need not consume a block. -/
theorem cubeDual_leafUnit_mul_occurrence_product_eq_zero_of_card_lt
    (h n : ℕ) (ell : PerfectLeaf h) (covers : Fin n → Option (Fin h))
    (value : Fin n → (PerfectLeaf h → Bool) → R)
    (hcard : n < h)
    (hvalue : ∀ f x b i, covers f = some b → i ∉ addressSiblingBlock h ell b →
      value f (cubeFlip i x) = value f x)
    (hconstant : ∀ f x, covers f = none →
      ∀ b i, i ∈ addressSiblingBlock h ell b →
        value f (cubeFlip i x) = value f x) :
    cubeDual (R := R) (fun x =>
      (1 - boolValue (R := R) (x ell)) * ∏ f : Fin n, value f x) = 0 := by
  classical
  apply cubeDual_special_mul_occurrence_product_eq_zero_of_card_lt
    (blocks := Finset.univ) (covers := covers)
    (coords := addressSiblingBlock h ell) (value := value)
    (hblocks := by
      intro b _
      obtain ⟨a, ha⟩ := addressSiblingBlock_nonempty h ell b
      exact ⟨a, ha⟩)
    (hcard := by simpa using hcard)
    (hcover_mem := by intro f b' _; exact Finset.mem_univ b')
    (hdisjoint := by
      intro b' _ b _ hne
      exact addressSiblingBlock_disjoint ell hne)
    (hvalue := by
      intro f x b i hc hci
      exact hvalue f x b i hc hci)
    (hconstant := by
      intro f x hc b _ i hi
      exact hconstant f x hc b i hi)
    (special := fun x => 1 - boolValue (R := R) (x ell))
    (hspecial := by
      intro b _ i hi x
      have hne : i ≠ ell := by
        intro heq
        subst i
        simpa [addressSiblingBlock] using hi
      have hne' : ell ≠ i := Ne.symm hne
      simp [cubeFlip, hne'])
    (htop := by simp [boolValue])

/-- Finset-indexed version of the distinguished-factor cancellation lemma.
Powers can be kept as powers inside a factor, so repeated source variables are
not discarded. -/
theorem cubeDual_special_mul_factor_product_eq_zero_of_card_lt
    {α β κ : Type} [Fintype α] [DecidableEq α] [DecidableEq β] [DecidableEq κ]
    (factors : Finset κ) (blocks : Finset β) (covers : κ → Option β)
    (coords : β → Finset α)
    (hblocks : ∀ b ∈ blocks, (coords b).Nonempty)
    (hcard : factors.card < blocks.card)
    (hcover_mem : ∀ f ∈ factors, ∀ b', covers f = some b' → b' ∈ blocks)
    (hdisjoint : ∀ b' ∈ blocks, ∀ b ∈ blocks, b' ≠ b →
      Disjoint (coords b') (coords b))
    (value : κ → (α → Bool) → R)
    (hvalue : ∀ f ∈ factors, ∀ x b' i, covers f = some b' → i ∉ coords b' →
      value f (cubeFlip i x) = value f x)
    (hconstant : ∀ f ∈ factors, ∀ x, covers f = none →
      ∀ b ∈ blocks, ∀ i ∈ coords b, value f (cubeFlip i x) = value f x)
    (special : (α → Bool) → R)
    (hspecial : ∀ b ∈ blocks, ∀ i ∈ coords b, ∀ x,
      special (cubeFlip i x) = special x)
    (htop : special (fun _ => true) * ∏ f ∈ factors, value f (fun _ => true) = 0) :
    cubeDual (R := R) (fun x => special x * ∏ f ∈ factors, value f x) = 0 := by
  classical
  obtain ⟨b, hb, huncovered⟩ :=
    exists_uncovered_block_of_card_lt factors blocks covers hcard
  obtain ⟨i, hi⟩ := hblocks b hb
  have hprod : ∀ x, (∏ f ∈ factors, value f (cubeFlip i x)) =
      ∏ f ∈ factors, value f x := by
    intro x
    apply Finset.prod_congr rfl
    intro f hf
    cases hc : covers f with
    | none => exact hconstant f hf x hc b hb i hi
    | some b' =>
        have hb' := hcover_mem f hf b' hc
        have hneq : b' ≠ b := by
          intro heq
          subst b'
          exact huncovered f hf hc
        have hcoord : i ∉ coords b' := by
          intro himem
          exact (Finset.disjoint_left.mp (hdisjoint b' hb' b hb hneq)) himem hi
        exact hvalue f hf x b' i hc hcoord
  have hflip : ∀ x,
      (fun y => special y * ∏ f ∈ factors, value f y) (cubeFlip i x) =
        (fun y => special y * ∏ f ∈ factors, value f y) x := by
    intro x
    simp only [hprod x, hspecial b hb i hi x]
  have hsum := cube_alt_sum_eq_zero_of_flip_invariant (R := R) i
    (fun x => special x * ∏ f ∈ factors, value f x) hflip
  have hmixed :
      cubeMixedDifference (R := R)
          (fun x => special x * ∏ f ∈ factors, value f x) = 0 := by
    rw [cubeMixedDifference]
    exact hsum
  rw [cubeDual, hmixed]
  simp [htop]

/-- The leaf-unit special factor is stable on each sibling block. -/
theorem cubeDual_leafUnit_mul_factor_product_eq_zero_of_card_lt
    {κ : Type} [DecidableEq κ]
    (h : ℕ) (ell : PerfectLeaf h) (factors : Finset κ)
    (covers : κ → Option (Fin h))
    (value : κ → (PerfectLeaf h → Bool) → R)
    (hcard : factors.card < h)
    (hcover_mem : ∀ f ∈ factors, ∀ b, covers f = some b → b ∈ Finset.univ)
    (hvalue : ∀ f ∈ factors, ∀ x b i, covers f = some b →
      i ∉ addressSiblingBlock h ell b → value f (cubeFlip i x) = value f x)
    (hconstant : ∀ f ∈ factors, ∀ x, covers f = none →
      ∀ b i, i ∈ addressSiblingBlock h ell b →
        value f (cubeFlip i x) = value f x) :
    cubeDual (R := R) (fun x =>
      (1 - boolValue (R := R) (x ell)) * ∏ f ∈ factors, value f x) = 0 := by
  classical
  apply cubeDual_special_mul_factor_product_eq_zero_of_card_lt
    factors Finset.univ covers (addressSiblingBlock h ell)
    (by
      intro b _
      obtain ⟨a, ha⟩ := addressSiblingBlock_nonempty h ell b
      exact ⟨a, ha⟩)
    (by simpa using hcard)
    hcover_mem
    (by
      intro b' _ b _ hne
      exact addressSiblingBlock_disjoint ell hne)
    value
    (by
      intro f hf x b i hc hci
      exact hvalue f hf x b i hc hci)
    (by
      intro f hf x hc b _ i hi
      exact hconstant f hf x hc b i hi)
    (fun x => 1 - boolValue (R := R) (x ell))
    (by
      intro b _ i hi x
      have hne : i ≠ ell := by
        intro heq
        subst i
        simpa [addressSiblingBlock] using hi
      simp [cubeFlip, Ne.symm hne])
    (by simp [boolValue])

/-- List-indexed version of block cancellation. The list length, not the number
of distinct values, counts repeated factor occurrences. -/
theorem cubeDual_special_mul_list_product_eq_zero_of_length_lt
    {α β κ : Type} [Fintype α] [DecidableEq α] [DecidableEq β] [DecidableEq κ]
    (xs : List κ) (blocks : Finset β) (covers : κ → Option β)
    (coords : β → Finset α)
    (hblocks : ∀ b ∈ blocks, (coords b).Nonempty)
    (hcard : xs.length < blocks.card)
    (hcover_mem : ∀ f ∈ xs, ∀ b', covers f = some b' → b' ∈ blocks)
    (hdisjoint : ∀ b' ∈ blocks, ∀ b ∈ blocks, b' ≠ b →
      Disjoint (coords b') (coords b))
    (value : κ → (α → Bool) → R)
    (hvalue : ∀ f ∈ xs, ∀ x b' i, covers f = some b' → i ∉ coords b' →
      value f (cubeFlip i x) = value f x)
    (hconstant : ∀ f ∈ xs, ∀ x, covers f = none →
      ∀ b ∈ blocks, ∀ i ∈ coords b, value f (cubeFlip i x) = value f x)
    (special : (α → Bool) → R)
    (hspecial : ∀ b ∈ blocks, ∀ i ∈ coords b, ∀ x,
      special (cubeFlip i x) = special x)
    (htop : special (fun _ => true) *
      (xs.map fun f => value f (fun _ => true)).prod = 0) :
    cubeDual (R := R) (fun x =>
      special x * (xs.map fun f => value f x).prod) = 0 := by
  classical
  have hcard' : xs.toFinset.card < blocks.card :=
    lt_of_le_of_lt (List.toFinset_card_le xs) hcard
  obtain ⟨b, hb, huncovered⟩ :=
    exists_uncovered_block_of_card_lt (factors := xs.toFinset) blocks covers hcard'
  obtain ⟨i, hi⟩ := hblocks b hb
  have hprod : ∀ x,
      (xs.map fun f => value f (cubeFlip i x)).prod =
        (xs.map fun f => value f x).prod := by
    intro x
    congr 1
    apply List.map_congr_left
    intro f hf
    cases hc : covers f with
    | none => exact hconstant f hf x hc b hb i hi
    | some b' =>
        have hb' := hcover_mem f hf b' hc
        have hneq : b' ≠ b := by
          intro heq
          subst b'
          exact huncovered f (List.mem_toFinset.mpr hf) hc
        have hcoord : i ∉ coords b' := by
          intro himem
          exact (Finset.disjoint_left.mp (hdisjoint b' hb' b hb hneq)) himem hi
        exact hvalue f hf x b' i hc hcoord
  have hflip : ∀ x,
      (fun y => special y * (xs.map fun f => value f y).prod) (cubeFlip i x) =
        (fun y => special y * (xs.map fun f => value f y).prod) x := by
    intro x
    simp only [hprod x, hspecial b hb i hi x]
  have hsum := cube_alt_sum_eq_zero_of_flip_invariant (R := R) i
    (fun x => special x * (xs.map fun f => value f x).prod) hflip
  have hmixed :
      cubeMixedDifference (R := R)
          (fun x => special x * (xs.map fun f => value f x).prod) = 0 := by
    rw [cubeMixedDifference]
    exact hsum
  rw [cubeDual, hmixed]
  simp [htop]

/-- The leaf-unit special factor is stable on each sibling block, while
remaining placeholder occurrences at the same leaf are block-local. -/
theorem cubeDual_leafUnit_mul_list_product_eq_zero_of_length_lt
    {κ : Type} [DecidableEq κ]
    (h : ℕ) (ell : PerfectLeaf h) (xs : List κ)
    (covers : κ → Option (Fin h))
    (value : κ → (PerfectLeaf h → Bool) → R)
    (hcard : xs.length < h)
    (hcover_mem : ∀ f ∈ xs, ∀ b, covers f = some b → b ∈ Finset.univ)
    (hvalue : ∀ f ∈ xs, ∀ x b i, covers f = some b →
      i ∉ addressSiblingBlock h ell b → value f (cubeFlip i x) = value f x)
    (hconstant : ∀ f ∈ xs, ∀ x, covers f = none →
      ∀ b i, i ∈ addressSiblingBlock h ell b →
        value f (cubeFlip i x) = value f x) :
    cubeDual (R := R) (fun x =>
      (1 - boolValue (R := R) (x ell)) * (xs.map fun f => value f x).prod) = 0 := by
  classical
  apply cubeDual_special_mul_list_product_eq_zero_of_length_lt
    xs Finset.univ covers (addressSiblingBlock h ell)
    (by
      intro b _
      obtain ⟨a, ha⟩ := addressSiblingBlock_nonempty h ell b
      exact ⟨a, ha⟩)
    (by simpa using hcard)
    hcover_mem
    (by
      intro b' _ b _ hne
      exact addressSiblingBlock_disjoint ell hne)
    value
    (by
      intro f hf x b i hc hci
      exact hvalue f hf x b i hc hci)
    (by
      intro f hf x hc b _ i hi
      exact hconstant f hf x hc b i hi)
    (fun x => 1 - boolValue (R := R) (x ell))
    (by
      intro b _ i hi x
      have hne : i ≠ ell := by
        intro heq
        subst i
        simpa [addressSiblingBlock] using hi
      simp [cubeFlip, Ne.symm hne])
    (by simp [boolValue])

/-- The all-true evaluation minus mixed difference is additive. -/
def cubeDualAddHom {α : Type} [Fintype α] [DecidableEq α] :
    ((α → Bool) → R) →+ R where
  toFun := cubeDual (R := R)
  map_zero' := by simp [cubeDual, cubeMixedDifference]
  map_add' f g := by
    simp [cubeDual, cubeMixedDifference, Finset.sum_add_distrib, mul_add,
      sub_add_sub_comm]


theorem cubeDual_congr {α : Type} [Fintype α] [DecidableEq α]
    (f g : (α → Bool) → R) (hfg : ∀ x, f x = g x) :
    cubeDual (R := R) f = cubeDual (R := R) g := by
  simp [cubeDual, cubeMixedDifference, hfg]

theorem cubeDual_eq_zero_of_pointwise {α : Type} [Fintype α] [DecidableEq α]
    (f : (α → Bool) → R) (hf : ∀ x, f x = 0) :
    cubeDual (R := R) f = 0 := by
  rw [cubeDual_congr f (fun _ => 0) hf]
  simp [cubeDual, cubeMixedDifference]
/-- The dual functional sends constants to themselves when the cube has a
coordinate, since the mixed difference pairs to zero. -/
theorem cubeDual_const_one {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] :
    cubeDual (R := R) (fun _ : α → Bool => 1) = 1 := by
  obtain ⟨i⟩ := ‹Nonempty α›
  have hsum := cube_alt_sum_eq_zero_of_flip_invariant (R := R) i
    (fun _ : α → Bool => (1 : R)) (by intro x; rfl)
  have hsum' : (∑ x : α → Bool, cubeSign (R := R) x) = 0 := by
    simpa using hsum
  simp [cubeDual, cubeMixedDifference, hsum']

/-- The dual functional annihilates the root mask: its value and full mixed
difference are both the all-true evaluation. -/
theorem cubeDual_rootMask_eq_zero {α : Type} [Fintype α] [DecidableEq α] :
    cubeDual (R := R) (cubeRootMask (R := R) (α := α)) = 0 := by
  classical
  have hsum :
      (∑ x : α → Bool, cubeSign (R := R) x * cubeRootMask (R := R) x) = 1 := by
    rw [Finset.sum_eq_single (fun _ : α => true)]
    · simp [cubeSign, cubeRootMask, boolValue]
    · intro x hx hne
      simp [cubeRootMask_eq_ite_allTrue, hne]
    · simp
  have htop : cubeRootMask (R := R) (fun _ : α => true) = 1 := by
    simp [cubeRootMask, boolValue]
  rw [cubeDual, cubeMixedDifference, htop, hsum]
  ring

/-- Multiplication by the root mask turns any cube function into a point mass
at the all-true assignment, so its full mixed difference is its top value. -/
theorem cubeMixedDifference_rootMask_mul {α : Type} [Fintype α] [DecidableEq α]
    (g : (α → Bool) → R) :
    cubeMixedDifference (R := R)
      (fun x => cubeRootMask (R := R) x * g x) = g (fun _ => true) := by
  classical
  have hsum :
      (∑ x : α → Bool,
        cubeSign (R := R) x * (cubeRootMask (R := R) x * g x)) =
        g (fun _ => true) := by
    rw [Finset.sum_eq_single (fun _ : α => true)]
    · simp [cubeSign, cubeRootMask, boolValue]
    · intro x hx hne
      simp [cubeRootMask_eq_ite_allTrue, hne]
    · simp
  exact hsum

/-- The dual functional annihilates every function divisible pointwise by the
root mask. -/
theorem cubeDual_rootMask_mul_eq_zero {α : Type} [Fintype α] [DecidableEq α]
    (g : (α → Bool) → R) :
    cubeDual (R := R) (fun x => cubeRootMask (R := R) x * g x) = 0 := by
  rw [cubeDual, cubeMixedDifference_rootMask_mul]
  simp [cubeRootMask_eq_ite_allTrue]

/-- Pull the Boolean-cube dual functional back along any assignment of input
variables, obtaining the additive functional used by the monomial bridge. -/
def cubePolynomialDual {α : Type} [Fintype α] [DecidableEq α]
    (assign : (α → Bool) → Address → R) :
    MvPolynomial Address R →+ R where
  toFun p :=
    MvPolynomial.eval₂ (RingHom.id R) (assign (fun _ => true)) p -
      ∑ x : α → Bool,
        cubeSign (R := R) x * MvPolynomial.eval₂ (RingHom.id R) (assign x) p
  map_zero' := by simp
  map_add' p q := by
    simp [MvPolynomial.eval₂_add, Finset.sum_add_distrib, mul_add,
      sub_add_sub_comm]


theorem cubePolynomialDual_sub_eval {α : Type} [Fintype α] [DecidableEq α]
    (assign : (α → Bool) → Address → R)
    (p q : MvPolynomial Address R) :
    cubePolynomialDual (R := R) assign (p - q) =
      cubeDual (R := R) (fun x =>
        MvPolynomial.eval₂ (RingHom.id R) (assign x) p) -
      cubeDual (R := R) (fun x =>
        MvPolynomial.eval₂ (RingHom.id R) (assign x) q) := by
  change
    (MvPolynomial.eval₂ (RingHom.id R) (assign (fun _ => true)) (p - q) -
      ∑ x : α → Bool,
        cubeSign (R := R) x * MvPolynomial.eval₂ (RingHom.id R) (assign x) (p - q)) =
      (MvPolynomial.eval₂ (RingHom.id R) (assign (fun _ => true)) p -
        ∑ x : α → Bool,
          cubeSign (R := R) x * MvPolynomial.eval₂ (RingHom.id R) (assign x) p) -
      (MvPolynomial.eval₂ (RingHom.id R) (assign (fun _ => true)) q -
        ∑ x : α → Bool,
          cubeSign (R := R) x * MvPolynomial.eval₂ (RingHom.id R) (assign x) q)
  simp only [eval₂_sub, Finset.sum_sub_distrib, mul_sub]
  ring
/-- The pulled-back dual sends one to one whenever the cube has a coordinate. -/
theorem cubePolynomialDual_one {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (assign : (α → Bool) → Address → R) :
    cubePolynomialDual (R := R) assign 1 = 1 := by
  obtain ⟨i⟩ := ‹Nonempty α›
  have hsum := cube_alt_sum_eq_zero_of_flip_invariant (R := R) i
    (fun _ : α → Bool => (1 : R)) (by intro x; rfl)
  have hsum' : (∑ x : α → Bool, cubeSign (R := R) x) = 0 := by
    simpa using hsum
  simp [cubePolynomialDual, hsum']

/-- A full-length prefix cylinder is the singleton leaf it names. -/
theorem perfectPrefixCylinder_full_eq_singleton (h : ℕ) (p : Fin h → Bool) :
    perfectPrefixCylinder h h le_rfl p = {p} := by
  classical
  ext a
  simp only [perfectPrefixCylinder, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · intro hp
    funext j
    exact hp j
  · intro hp
    subst a
    intro j
    rfl

/-- Convert a list address into its finite bit-indexed prefix. -/
def addressBits (p : Address) : Fin p.length → Bool :=
  fun j => p.get j

/-- The full leaf label encoded by an address of exactly the tree height. -/
def addressBitsAt (h : ℕ) (p : Address) (hp : p.length = h) : PerfectLeaf h :=
  fun j => p.get (Fin.cast hp.symm j)

/-- The leaf labels below an address in a complete tree, or the empty set for
an invalid (too long) address. -/
def perfectAddressCylinder (h : ℕ) (p : Address) : Finset (PerfectLeaf h) :=
  if hp : p.length ≤ h then
    perfectPrefixCylinder h p.length hp (addressBits p)
  else ∅

/-- Boolean product substitution for an input variable at address `p`. -/
def perfectInputValue (h : ℕ) (x : PerfectLeaf h → Bool) (p : Address) : R :=
  if hp : p.length ≤ h then
    ∏ a ∈ perfectPrefixCylinder h p.length hp (addressBits p), boolValue (R := R) (x a)
  else 0


/-- The leaves below a non-leaf address split into its two disjoint child
cylinders. -/
theorem perfectAddressCylinder_children (h : ℕ) (p : Address)
    (hk : p.length + 1 ≤ h) :
    perfectAddressCylinder h (p ++ [false]) ∪ perfectAddressCylinder h (p ++ [true]) =
      perfectAddressCylinder h p := by
  classical
  ext a
  have hparent : p.length ≤ h := by omega
  have hchild : (p ++ [false]).length ≤ h := by simpa using hk
  have hlast : p.length < h := by omega
  have hchildT : (p ++ [true]).length ≤ h := by simpa using hk
  simp only [Finset.mem_union, perfectAddressCylinder, List.length_append,
    List.length_singleton]
  simp only [dif_pos hparent, dif_pos hk, perfectPrefixCylinder,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (hp | hp) j
    · have hjc : j.val < (p ++ [false]).length := by
        simpa using (show j.val < p.length + 1 by omega)
      have hsame := hp ⟨j.val, hjc⟩
      simpa [addressBits, List.get_eq_getElem, List.getElem_append_left] using hsame
    · have hjc : j.val < (p ++ [true]).length := by
        simpa using (show j.val < p.length + 1 by omega)
      have hsame := hp ⟨j.val, hjc⟩
      simpa [addressBits, List.get_eq_getElem, List.getElem_append_left] using hsame
  · intro hp
    by_cases hb : a ⟨p.length, hlast⟩ = false
    · left
      intro j
      by_cases hj : j.val < p.length
      · have hsame := hp ⟨j.val, hj⟩
        simp only [addressBits, List.get_eq_getElem]
        rw [List.getElem_append_left hj]
        exact hsame
      · have hjlast : j.val = p.length := by
          have hlen : (p ++ [false]).length = p.length + 1 := by simp
          omega
        have jEq : j = ⟨p.length, by simp⟩ := Fin.ext hjlast
        subst j
        simpa [addressBits, List.get_eq_getElem, List.getElem_append_right] using hb
    · right
      have hb' : a ⟨p.length, hlast⟩ = true := by
        cases ha : a ⟨p.length, hlast⟩ <;> simp_all
      intro j
      by_cases hj : j.val < p.length
      · have hsame := hp ⟨j.val, hj⟩
        simp only [addressBits, List.get_eq_getElem]
        rw [List.getElem_append_left hj]
        exact hsame
      · have hjlast : j.val = p.length := by
          have hlen : (p ++ [true]).length = p.length + 1 := by simp
          omega

        have jEq : j = ⟨p.length, by simp⟩ := Fin.ext hjlast
        subst j
        simpa [addressBits, List.get_eq_getElem, List.getElem_append_right] using hb'

/-- The two child prefix cylinders are disjoint, because their final bits
differ. -/
theorem perfectAddressCylinder_children_disjoint (h : ℕ) (p : Address)
    (hk : p.length + 1 ≤ h) :
    Disjoint (perfectAddressCylinder h (p ++ [false]))
      (perfectAddressCylinder h (p ++ [true])) := by
  classical
  have hlast : p.length < h := by omega
  have hchildF : (p ++ [false]).length ≤ h := by simpa using hk
  have hchildT : (p ++ [true]).length ≤ h := by simpa using hk
  apply Finset.disjoint_left.mpr
  intro a hF hT
  simp only [perfectAddressCylinder, List.length_append, List.length_singleton,
    dif_pos hk, perfectPrefixCylinder, Finset.mem_filter, Finset.mem_univ, true_and] at hF hT
  have hf := hF ⟨p.length, by simp⟩
  have ht := hT ⟨p.length, by simp⟩
  have hfalse : a ⟨p.length, hlast⟩ = false := by
    simpa [addressBits, List.get_eq_getElem, List.getElem_append_right] using hf
  have htrue : a ⟨p.length, hlast⟩ = true := by
    simpa [addressBits, List.get_eq_getElem, List.getElem_append_right] using ht
  cases hfalse.symm.trans htrue
theorem perfectAddressCylinder_root (h : ℕ) :
    perfectAddressCylinder h [] = Finset.univ := by
  classical
  simp [perfectAddressCylinder, perfectPrefixCylinder, addressBits]

theorem perfectAddressCylinder_eq_singleton_of_length
    (h : ℕ) (p : Address) (hp : p.length = h) :
    perfectAddressCylinder h p = {addressBitsAt h p hp} := by
  subst h
  simp only [perfectAddressCylinder, dif_pos (le_rfl), perfectPrefixCylinder_full_eq_singleton]
  have hbits : addressBitsAt p.length p (by rfl) = addressBits p := by
    funext j
    rfl
  exact congrArg (fun a : PerfectLeaf p.length => ({a} : Finset (PerfectLeaf p.length)))
    hbits.symm

theorem perfectInputValue_root (h : ℕ) (x : PerfectLeaf h → Bool) :
    perfectInputValue h x [] = cubeRootMask (R := R) x := by
  simp [perfectInputValue, perfectPrefixCylinder, cubeRootMask, addressBits]

theorem perfectInputValue_leaf (h : ℕ) (p : Address) (hp : p.length = h)
    (x : PerfectLeaf h → Bool) :
    perfectInputValue h x p = boolValue (R := R) (x (addressBitsAt h p hp)) := by
  subst h
  have hbits : addressBitsAt p.length p (by rfl) = addressBits p := by
    funext j
    rfl
  simp only [perfectInputValue, dif_pos (le_rfl), perfectPrefixCylinder_full_eq_singleton]
  rw [hbits]
  simp [boolValue]

theorem perfectInputValue_eq_cylinder_product (h : ℕ) (p : Address)
    (hp : p.length ≤ h) (x : PerfectLeaf h → Bool) :
    perfectInputValue h x p =
      ∏ a ∈ perfectAddressCylinder h p, boolValue (R := R) (x a) := by
  simp [perfectInputValue, perfectAddressCylinder, hp]

/-- A prefix-product input depends only on its own leaf cylinder. -/
theorem perfectInputValue_flip_eq_of_not_mem
    (h : ℕ) (p : Address) (hp : p.length ≤ h)
    (x : PerfectLeaf h → Bool) (i : PerfectLeaf h)
    (hi : i ∉ perfectAddressCylinder h p) :
    perfectInputValue (R := R) h (cubeFlip i x) p = perfectInputValue (R := R) h x p := by
  rw [perfectInputValue_eq_cylinder_product (R := R) h p hp (cubeFlip i x),
    perfectInputValue_eq_cylinder_product (R := R) h p hp x]
  apply Finset.prod_congr rfl
  intro a ha
  have hne : a ≠ i := by
    intro heq
    subst a
    exact hi ha
  simp [cubeFlip, hne]

/-- If a prefix contains `ell`, its conjunction is annihilated by the leaf
unit at `ell`. -/
theorem perfectInputValue_mul_leafUnit_eq_zero_of_mem
    (h : ℕ) (p : Address) (hp : p.length ≤ h)
    (ell : PerfectLeaf h) (x : PerfectLeaf h → Bool)
    (hmem : ell ∈ perfectAddressCylinder h p) :
    perfectInputValue (R := R) h x p *
      (1 - boolValue (R := R) (x ell)) = 0 := by
  by_cases hx : x ell = true
  · simp [boolValue, hx]
  · have hx' : x ell = false := Bool.eq_false_of_not_eq_true hx
    have hzero : perfectInputValue (R := R) h x p = (0 : R) := by
      rw [perfectInputValue_eq_cylinder_product (R := R) h p hp x]
      exact Finset.prod_eq_zero hmem (by simp [boolValue, hx'])
    rw [hzero]
    simp [boolValue, hx']

/-- Every valid prefix cylinder that avoids `ell` is contained in one sibling
block of its path. -/
theorem perfectAddressCylinder_subset_siblingBlock_of_not_mem
    (h : ℕ) (p : Address) (hp : p.length ≤ h)
    (ell : PerfectLeaf h) (hell : ell ∉ perfectAddressCylinder h p) :
    ∃ i : Fin h, perfectAddressCylinder h p ⊆ addressSiblingBlock h ell i := by
  have hprefix : ell ∉
      perfectPrefixCylinder h p.length hp (addressBits p) := by
    intro hm
    apply hell
    simpa [perfectAddressCylinder, hp] using hm
  obtain ⟨i, hi⟩ :=
    prefixCylinder_subset_some_addressSiblingBlock h p.length hp ell
      (addressBits p) hprefix
  refine ⟨i, ?_⟩
  intro a ha
  apply hi
  simpa [perfectAddressCylinder, hp] using ha

/-- The input value at a branch is the product of its two child input values. -/
theorem perfectInputValue_children (h : ℕ) (p : Address)
    (hk : p.length + 1 ≤ h) (x : PerfectLeaf h → Bool) :
    perfectInputValue (R := R) h x p =
      perfectInputValue (R := R) h x (p ++ [false]) *
        perfectInputValue (R := R) h x (p ++ [true]) := by
  have hparent : p.length ≤ h := by omega
  have hchildF : (p ++ [false]).length ≤ h := by simpa using hk
  have hchildT : (p ++ [true]).length ≤ h := by simpa using hk
  rw [perfectInputValue_eq_cylinder_product h p hparent x,
    perfectInputValue_eq_cylinder_product h (p ++ [false]) hchildF x,
    perfectInputValue_eq_cylinder_product h (p ++ [true]) hchildT x]
  rw [← perfectAddressCylinder_children h p hk,
    Finset.prod_union (perfectAddressCylinder_children_disjoint h p hk)]

/-- Every finite product of Boolean indicators is itself Boolean-valued. -/
theorem boolValue_prod_eq_zero_or_one {α : Type} [DecidableEq α]
    (s : Finset α) (b : α → Bool) :
    (∏ i ∈ s, boolValue (R := R) (b i)) = 0 ∨
      (∏ i ∈ s, boolValue (R := R) (b i)) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      cases hb : b a with
      | false => simp [boolValue, hb]
      | true =>
          simp only [boolValue, hb, if_true, one_mul]
          exact ih

/-- Inputs produced by a prefix product are always Boolean values. -/
theorem perfectInputValue_eq_zero_or_one (h : ℕ) (x : PerfectLeaf h → Bool)
    (p : Address) :
    perfectInputValue (R := R) h x p = (0 : R) ∨ perfectInputValue (R := R) h x p = 1 := by
  by_cases hp : p.length ≤ h
  · rw [perfectInputValue_eq_cylinder_product (R := R) h p hp x]
    exact boolValue_prod_eq_zero_or_one (R := R) _ _
  · simp [perfectInputValue, hp]

/-- The three branch constraints vanish whenever the parent is the product of
two Boolean-valued children. -/
theorem branchConstraints_zero_of_booleanChildren (a b c : R)
    (hab : a = b * c) (hb : b * b = b) (hc : c * c = c) :
    b * c * (1 - a) = 0 ∧ a * (1 - b) = 0 ∧ a * (1 - c) = 0 := by
  rw [hab]
  constructor
  · calc
      b * c * (1 - b * c) = b * c - b * c * (b * c) := by ring
      _ = b * c - (b * b) * (c * c) := by ring
      _ = 0 := by rw [hb, hc]; ring
  constructor
  · calc
      b * c * (1 - b) = b * c - b * b * c := by ring
      _ = 0 := by rw [hb]; ring
  · calc
      _ = b * c - b * (c * c) := by ring
      _ = 0 := by rw [hc]; ring



/-- Every internal gate generator evaluates to zero under the prefix-product
substitution, over an arbitrary field. -/
theorem perfectTree_branchGenerators_eval_zero {R : Type} [Field R]
    (h : ℕ) (x : PerfectLeaf h → Bool) (p : Address) (hp : p.length < h) :
    MvPolynomial.eval₂ (RingHom.id R) (perfectInputValue (R := R) h x)
        (generator (R := R) (perfectTree h) (.forward p)) = 0 ∧
    MvPolynomial.eval₂ (RingHom.id R) (perfectInputValue (R := R) h x)
        (generator (R := R) (perfectTree h) (.left p)) = 0 ∧
    MvPolynomial.eval₂ (RingHom.id R) (perfectInputValue (R := R) h x)
        (generator (R := R) (perfectTree h) (.right p)) = 0 := by
  obtain ⟨l, r, hs⟩ := subtree_perfectTree_branch_of_lt h p hp
  have hk : p.length + 1 ≤ h := by omega
  have hab := perfectInputValue_children (R := R) h p hk x
  have hb : perfectInputValue (R := R) h x (p ++ [false]) *
      perfectInputValue (R := R) h x (p ++ [false]) =
        perfectInputValue (R := R) h x (p ++ [false]) := by
    rcases perfectInputValue_eq_zero_or_one (R := R) h x (p ++ [false]) with q | q
    · simp [q]
    · simp [q]
  have hc : perfectInputValue (R := R) h x (p ++ [true]) *
      perfectInputValue (R := R) h x (p ++ [true]) =
        perfectInputValue (R := R) h x (p ++ [true]) := by
    rcases perfectInputValue_eq_zero_or_one (R := R) h x (p ++ [true]) with q | q
    · simp [q]
    · simp [q]
  have hconstraints := branchConstraints_zero_of_booleanChildren
    (perfectInputValue (R := R) h x p)
    (perfectInputValue (R := R) h x (p ++ [false]))
    (perfectInputValue (R := R) h x (p ++ [true])) hab hb hc
  constructor
  · have heval :
      MvPolynomial.eval₂ (RingHom.id R) (perfectInputValue h x)
          (generator (R := R) (perfectTree h) (.forward p)) =
        perfectInputValue h x (p ++ [false]) *
          perfectInputValue h x (p ++ [true]) *
            (1 - perfectInputValue h x p) := by
        simp [generator, hs]
    rw [heval]
    exact hconstraints.1
  constructor
  · have heval :
      MvPolynomial.eval₂ (RingHom.id R) (perfectInputValue h x)
          (generator (R := R) (perfectTree h) (.left p)) =
        perfectInputValue h x p *
          (1 - perfectInputValue h x (p ++ [false])) := by
        simp [generator, hs]
    rw [heval]
    exact hconstraints.2.1
  · have heval :
      MvPolynomial.eval₂ (RingHom.id R) (perfectInputValue h x)
          (generator (R := R) (perfectTree h) (.right p)) =
        perfectInputValue h x p *
          (1 - perfectInputValue h x (p ++ [true])) := by
        simp [generator, hs]
    rw [heval]
    exact hconstraints.2.2

/-- Every Boolean generator vanishes at the Boolean-valued prefix assignment. -/
theorem perfectTree_booleanGenerator_eval_zero {R : Type} [Field R]
    (h : ℕ) (x : PerfectLeaf h → Bool) (p : Address) :
    MvPolynomial.eval₂ (RingHom.id R) (perfectInputValue (R := R) h x)
        (generator (R := R) (perfectTree h) (.boolean p)) = 0 := by
  cases hs : subtree (perfectTree h) p with
  | none => simp [generator, hs]
  | some t =>
      have heval :
          MvPolynomial.eval₂ (RingHom.id R) (perfectInputValue (R := R) h x)
              (generator (R := R) (perfectTree h) (.boolean p)) =
            perfectInputValue (R := R) h x p *
                perfectInputValue (R := R) h x p -
              perfectInputValue (R := R) h x p := by
        simp [generator, hs]
      rw [heval]
      rcases perfectInputValue_eq_zero_or_one (R := R) h x p with q | q
      · simp [q]
      · simp [q]

/-- At a leaf address, the leaf unit is exactly `1 - z_i` under the
prefix-product assignment. -/
theorem perfectTree_leafGenerator_eval {R : Type} [Field R]
    (h : ℕ) (x : PerfectLeaf h → Bool) (p : Address) (hp : p.length = h) :
    MvPolynomial.eval₂ (RingHom.id R) (perfectInputValue (R := R) h x)
        (generator (R := R) (perfectTree h) (.leaf p)) =
      1 - boolValue (R := R) (x (addressBitsAt h p hp)) := by
  have hs := subtree_perfectTree_leaf_of_eq h p hp
  have heval :
      MvPolynomial.eval₂ (RingHom.id R) (perfectInputValue (R := R) h x)
          (generator (R := R) (perfectTree h) (.leaf p)) =
        1 - perfectInputValue (R := R) h x p := by
    simp [generator, hs]
  rw [heval, perfectInputValue_leaf h p hp x]

/-- The root generator becomes the full Boolean conjunction of the leaves. -/
theorem perfectTree_rootGenerator_eval {R : Type} [Field R]
    (h : ℕ) (x : PerfectLeaf h → Bool) :
    MvPolynomial.eval₂ (RingHom.id R) (perfectInputValue (R := R) h x)
        (generator (R := R) (perfectTree h) .root) =
      cubeRootMask (R := R) x := by
  simp [generator, perfectInputValue_root]

/-- The explicitly classified value of a port under the perfect-tree
substitution; invalid leaf addresses are assigned zero. -/
def perfectPortValue {R : Type} [Field R] (h : ℕ) (x : PerfectLeaf h → Bool) :
    Port → R
  | .root => cubeRootMask (R := R) x
  | .leaf p =>
      if hp : p.length = h then
        1 - boolValue (R := R) (x (addressBitsAt h p hp))
      else 0
  | .forward _ | .left _ | .right _ | .boolean _ => 0

/-- The port valuation is precisely the evaluated generator, including the
zero value of malformed port addresses. -/
theorem perfectTree_portGenerator_eval {R : Type} [Field R]
    (h : ℕ) (x : PerfectLeaf h → Bool) (q : Port) :
    MvPolynomial.eval₂ (RingHom.id R) (perfectInputValue (R := R) h x)
        (generator (R := R) (perfectTree h) q) =
      perfectPortValue (R := R) h x q := by
  cases q with
  | root => simpa [perfectPortValue] using perfectTree_rootGenerator_eval (R := R) h x
  | leaf p =>
      by_cases hp : p.length = h
      · simpa [perfectPortValue, hp] using perfectTree_leafGenerator_eval (R := R) h x p hp
      · rcases lt_or_gt_of_ne hp with hlt | hgt
        · obtain ⟨l, r, hs⟩ := subtree_perfectTree_branch_of_lt h p hlt
          simp [perfectPortValue, hp, generator, hs]
        · have hs := subtree_perfectTree_none_of_gt h p hgt
          simp [perfectPortValue, hp, generator, hs]
  | forward p =>
      by_cases hlt : p.length < h
      · exact (perfectTree_branchGenerators_eval_zero (R := R) h x p hlt).1
      · by_cases heq : p.length = h
        · have hs := subtree_perfectTree_leaf_of_eq h p heq
          simp [generator, perfectPortValue, hs]
        · have hgt : h < p.length := by omega
          have hs := subtree_perfectTree_none_of_gt h p hgt
          simp [generator, perfectPortValue, hs]
  | left p =>
      by_cases hlt : p.length < h
      · exact (perfectTree_branchGenerators_eval_zero (R := R) h x p hlt).2.1
      · by_cases heq : p.length = h
        · have hs := subtree_perfectTree_leaf_of_eq h p heq
          simp [generator, perfectPortValue, hs]
        · have hgt : h < p.length := by omega
          have hs := subtree_perfectTree_none_of_gt h p hgt
          simp [generator, perfectPortValue, hs]
  | right p =>
      by_cases hlt : p.length < h
      · exact (perfectTree_branchGenerators_eval_zero (R := R) h x p hlt).2.2
      · by_cases heq : p.length = h
        · have hs := subtree_perfectTree_leaf_of_eq h p heq
          simp [generator, perfectPortValue, hs]
        · have hgt : h < p.length := by omega
          have hs := subtree_perfectTree_none_of_gt h p hgt
          simp [generator, perfectPortValue, hs]
  | boolean p => simpa [perfectPortValue] using perfectTree_booleanGenerator_eval_zero (R := R) h x p

/-- Combine input and port values into a single source-variable assignment. -/
def perfectSourcePoint {R : Type} [Field R] (h : ℕ) (x : PerfectLeaf h → Bool) :
    SourceIndex → R
  | .inl p => perfectInputValue (R := R) h x p
  | .inr q => perfectPortValue (R := R) h x q

/-- The zero-placeholder source assignment used for the second certificate
evaluation. -/
def perfectZeroPoint {R : Type} [Field R] (h : ℕ) (x : PerfectLeaf h → Bool) :
    SourceIndex → R
  | .inl p => perfectInputValue (R := R) h x p
  | .inr _ => 0

/-- Evaluation of source generators followed by the input substitution is the
single source assignment `perfectSourcePoint`. -/
theorem perfectSourceGenerators_pointwise {R : Type} [Field R]
    (h : ℕ) (x : PerfectLeaf h → Bool) (v : SourceIndex) :
    MvPolynomial.eval₂ (RingHom.id R) (perfectInputValue (R := R) h x)
        (sourceGenerators (perfectTree h) v) =
      perfectSourcePoint (R := R) h x v := by
  cases v with
  | inl p => simp [sourceGenerators, perfectSourcePoint]
  | inr q => simpa [sourceGenerators, perfectSourcePoint] using
      perfectTree_portGenerator_eval (R := R) h x q

/-- Nested evaluation of an arbitrary source polynomial becomes evaluation at
the pointwise substituted source variables. -/
theorem perfectSource_eval_assoc {R : Type} [Field R]
    (h : ℕ) (x : PerfectLeaf h → Bool) (c : MvPolynomial SourceIndex R) :
    MvPolynomial.eval₂ (RingHom.id R) (perfectInputValue (R := R) h x)
        (MvPolynomial.eval₂ C (sourceGenerators (perfectTree h)) c) =
      MvPolynomial.eval₂ (RingHom.id R) (perfectSourcePoint (R := R) h x) c := by
  have hpoint :
      perfectSourcePoint (R := R) h x =
        fun v => MvPolynomial.eval₂ (RingHom.id R) (perfectInputValue (R := R) h x)
          (sourceGenerators (perfectTree h) v) := by
    funext v
    exact (perfectSourceGenerators_pointwise (R := R) h x v).symm
  rw [hpoint]
  exact (MvPolynomial.eval₂_assoc (RingHom.id R)
    (perfectInputValue (R := R) h x) (sourceGenerators (perfectTree h)) c).symm

theorem perfectZeroPoint_pointwise {R : Type} [Field R]
    (h : ℕ) (x : PerfectLeaf h → Bool) (v : SourceIndex) :
    MvPolynomial.eval₂ (RingHom.id R) (perfectInputValue (R := R) h x)
        (sourceZero v) = perfectZeroPoint (R := R) h x v := by
  cases v with
  | inl p => simp [sourceZero, perfectZeroPoint]
  | inr q => simp [sourceZero, perfectZeroPoint]

theorem perfectZero_eval_assoc {R : Type} [Field R]
    (h : ℕ) (x : PerfectLeaf h → Bool) (c : MvPolynomial SourceIndex R) :
    MvPolynomial.eval₂ (RingHom.id R) (perfectInputValue (R := R) h x)
        (MvPolynomial.eval₂ C sourceZero c) =
      MvPolynomial.eval₂ (RingHom.id R) (perfectZeroPoint (R := R) h x) c := by
  have hpoint :
      perfectZeroPoint (R := R) h x =
        fun v => MvPolynomial.eval₂ (RingHom.id R) (perfectInputValue (R := R) h x)
          (sourceZero v) := by
    funext v
    exact (perfectZeroPoint_pointwise (R := R) h x v).symm
  rw [hpoint]
  exact (MvPolynomial.eval₂_assoc (RingHom.id R)
    (perfectInputValue (R := R) h x) sourceZero c).symm

theorem perfectSource_monomial_eval {R : Type} [Field R]
    (h : ℕ) (x : PerfectLeaf h → Bool) (e : SourceIndex →₀ ℕ) (a : R) :
    MvPolynomial.eval₂ (RingHom.id R) (perfectSourcePoint (R := R) h x)
        (MvPolynomial.monomial e a) =
      a * ((sourceExponentList e).map
        (perfectSourcePoint (R := R) h x)).prod := by
  rw [MvPolynomial.eval₂_monomial, ← sourceExponentList_prod]
  simp

theorem perfectZero_monomial_eval {R : Type} [Field R]
    (h : ℕ) (x : PerfectLeaf h → Bool) (e : SourceIndex →₀ ℕ) (a : R) :
    MvPolynomial.eval₂ (RingHom.id R) (perfectZeroPoint (R := R) h x)
        (MvPolynomial.monomial e a) =
      a * ((sourceExponentList e).map
        (perfectZeroPoint (R := R) h x)).prod := by
  rw [MvPolynomial.eval₂_monomial, ← sourceExponentList_prod]
  simp

theorem existsUnique_leaf_addressSiblingBlock {h : ℕ}
    (ell a : Fin h → Bool) (hne : a ≠ ell) :
    ∃! i : Fin h, a ∈ addressSiblingBlock h ell i := by
  have hell : ell ∉ perfectPrefixCylinder h h le_rfl a := by
    rw [perfectPrefixCylinder_full_eq_singleton]
    simpa using hne.symm
  obtain ⟨i, hsub⟩ :=
    prefixCylinder_subset_some_addressSiblingBlock h h le_rfl ell a hell
  have ha : a ∈ perfectPrefixCylinder h h le_rfl a := by
    rw [perfectPrefixCylinder_full_eq_singleton]
    simp
  refine ⟨i, hsub ha, ?_⟩
  intro j hj
  by_contra hne'
  have hd := addressSiblingBlock_disjoint ell hne'
  exact (Finset.disjoint_left.mp hd) hj (hsub ha)

/-- Assign every valid input or non-distinguished leaf factor to its unique
sibling block; factors constant on each block receive no block. -/
noncomputable def perfectSourceFactorCover (h : ℕ) (ell : PerfectLeaf h) :
    SourceIndex → Option (Fin h)
  | .inl p =>
      if hp : p.length ≤ h then
        if hm : ell ∈ perfectAddressCylinder h p then none
        else
          some (Classical.choose
            (perfectAddressCylinder_subset_siblingBlock_of_not_mem h p hp ell hm))
      else none
  | .inr (.leaf p) =>
      if hp : p.length = h then
        if hne : addressBitsAt h p hp ≠ ell then
          some (Classical.choose
            (ExistsUnique.exists
              (existsUnique_leaf_addressSiblingBlock ell (addressBitsAt h p hp) hne)))
        else none
      else none
  | .inr _ => none

theorem perfectSourceFactorCover_input_spec (h : ℕ) (ell : PerfectLeaf h)
    (p : Address) (hp : p.length ≤ h)
    (hm : ell ∉ perfectAddressCylinder h p) :
    ∃ i, perfectSourceFactorCover h ell (.inl p) = some i ∧
      perfectAddressCylinder h p ⊆ addressSiblingBlock h ell i := by
  have hsub :=
    Classical.choose_spec
      (perfectAddressCylinder_subset_siblingBlock_of_not_mem h p hp ell hm)
  refine ⟨Classical.choose
      (perfectAddressCylinder_subset_siblingBlock_of_not_mem h p hp ell hm), ?_, ?_⟩
  · simp [perfectSourceFactorCover, hp, hm]
  · simpa using hsub

theorem perfectSourceFactorCover_leaf_spec (h : ℕ) (ell : PerfectLeaf h)
    (p : Address) (hp : p.length = h)
    (hne : addressBitsAt h p hp ≠ ell) :
    ∃ i, perfectSourceFactorCover h ell (.inr (.leaf p)) = some i ∧
      addressBitsAt h p hp ∈ addressSiblingBlock h ell i := by
  let a := addressBitsAt h p hp
  have huniq := existsUnique_leaf_addressSiblingBlock ell a hne
  have hmem := (Classical.choose_spec (ExistsUnique.exists huniq))
  refine ⟨Classical.choose (ExistsUnique.exists huniq), ?_, ?_⟩
  · simp [perfectSourceFactorCover, hp, hne, a]
  · simpa [a] using hmem

theorem perfectSourcePoint_flip_eq_of_cover {R : Type} [Field R]
    (h : ℕ) (ell : PerfectLeaf h) (v : SourceIndex) (x : PerfectLeaf h → Bool)
    (b : Fin h) (i : PerfectLeaf h) (hc : perfectSourceFactorCover h ell v = some b)
    (hi : i ∉ addressSiblingBlock h ell b) :
    perfectSourcePoint (R := R) h (cubeFlip i x) v =
      perfectSourcePoint (R := R) h x v := by
  classical
  cases v with
  | inl p =>
      by_cases hp : p.length ≤ h
      · by_cases hm : ell ∈ perfectAddressCylinder h p
        · simp [perfectSourceFactorCover, hp, hm] at hc
        · obtain ⟨b', hb', hsub⟩ :=
            perfectSourceFactorCover_input_spec h ell p hp hm
          have hbb : b' = b := Option.some.inj (hb'.symm.trans hc)
          subst b
          have hnot : i ∉ perfectAddressCylinder h p := by
            intro himem
            exact hi (hsub himem)
          exact perfectInputValue_flip_eq_of_not_mem h p hp x i hnot
      · have hnotle : ¬ p.length ≤ h := by omega
        simp [perfectSourceFactorCover, hnotle] at hc
  | inr q =>
      cases q with
      | root => simp [perfectSourceFactorCover] at hc
      | leaf p =>
          by_cases hp : p.length = h
          · by_cases hne : addressBitsAt h p hp ≠ ell
            · obtain ⟨b', hb', ha⟩ :=
                perfectSourceFactorCover_leaf_spec h ell p hp hne
              have hbb : b' = b := Option.some.inj (hb'.symm.trans hc)
              subst b
              have hnot : i ≠ addressBitsAt h p hp := by
                intro heq
                subst i
                exact hi ha
              simp [perfectSourcePoint, perfectPortValue, hp, cubeFlip, Ne.symm hnot]
            · simp [perfectSourceFactorCover, hp, hne] at hc
          · simp [perfectSourceFactorCover, hp] at hc
      | forward p => simp [perfectSourceFactorCover] at hc
      | left p => simp [perfectSourceFactorCover] at hc
      | right p => simp [perfectSourceFactorCover] at hc
      | boolean p => simp [perfectSourceFactorCover] at hc

theorem perfectSourcePoint_flip_eq_of_no_cover {R : Type} [Field R]
    (h : ℕ) (ell : PerfectLeaf h) (v : SourceIndex) (x : PerfectLeaf h → Bool)
    (b : Fin h) (i : PerfectLeaf h) (hc : perfectSourceFactorCover h ell v = none)
    (hnotRoot : v ≠ Sum.inr Port.root)
    (havoid : ∀ p, v = Sum.inl p → ell ∉ perfectAddressCylinder h p)
    (hi : i ∈ addressSiblingBlock h ell b) :
    perfectSourcePoint (R := R) h (cubeFlip i x) v =
      perfectSourcePoint (R := R) h x v := by
  classical
  cases v with
  | inl p =>
      by_cases hp : p.length ≤ h
      · have hm : ell ∉ perfectAddressCylinder h p := havoid p rfl
        obtain ⟨b', hb', _⟩ := perfectSourceFactorCover_input_spec h ell p hp hm
        simp [hb'] at hc
      · simp [perfectSourcePoint, perfectInputValue, hp]
  | inr q =>
      cases q with
      | root => exact False.elim (hnotRoot rfl)
      | leaf p =>
          by_cases hp : p.length = h
          · by_cases hne : addressBitsAt h p hp ≠ ell
            · obtain ⟨b', hb', _⟩ :=
                perfectSourceFactorCover_leaf_spec h ell p hp hne
              simp [hb'] at hc
            · have ha : addressBitsAt h p hp = ell := not_not.mp hne
              have hile : i ≠ ell := by
                intro heq
                subst i
                simp [addressSiblingBlock] at hi
              simp [perfectSourcePoint, perfectPortValue, hp, ha, cubeFlip, Ne.symm hile]
          · simp [perfectSourcePoint, perfectPortValue, hp]
      | forward p => simp [perfectSourcePoint, perfectPortValue]
      | left p => simp [perfectSourcePoint, perfectPortValue]
      | right p => simp [perfectSourcePoint, perfectPortValue]
      | boolean p => simp [perfectSourcePoint, perfectPortValue]

/-- Every occurrence in a leaf-bearing monomial except factors whose prefix
contains the distinguished leaf is annihilated by an uncovered sibling block. -/
theorem perfectSource_leafUnit_list_term_dual_zero {R : Type} [Field R]
    (h : ℕ) (ell : PerfectLeaf h) (xs : List SourceIndex)
    (hlen : xs.length < h)
    (havoid : ∀ v ∈ xs, ∀ p, v = Sum.inl p →
      ell ∉ perfectAddressCylinder h p)
    (hnotRoot : ∀ v ∈ xs, v ≠ Sum.inr Port.root) :
    cubeDual (R := R) (fun x =>
      (1 - boolValue (R := R) (x ell)) *
        (xs.map fun v => perfectSourcePoint (R := R) h x v).prod) = 0 := by
  apply cubeDual_leafUnit_mul_list_product_eq_zero_of_length_lt
    (h := h) (ell := ell) (xs := xs)
    (covers := perfectSourceFactorCover h ell)
    (value := fun v x => perfectSourcePoint (R := R) h x v)
    hlen
    (by intro v hv b hc; exact Finset.mem_univ b)
    (by
      intro v hv x b i hc hci
      exact perfectSourcePoint_flip_eq_of_cover h ell v x b i hc hci)
    (by
      intro v hv x hc b i hi
      exact perfectSourcePoint_flip_eq_of_no_cover h ell v x b i hc
        (hnotRoot v hv) (havoid v hv) hi)

theorem perfectTree_source_monomial_dual_zero (h : ℕ)
    (e : SourceIndex →₀ ℕ) (a : R) (he : e.sum (fun _ k => k) < h + 1) :
    cubePolynomialDual (perfectInputValue (R := R) h)
      (MvPolynomial.eval₂ C (sourceGenerators (perfectTree h))
          (MvPolynomial.monomial e a) -
        MvPolynomial.eval₂ C sourceZero
          (MvPolynomial.monomial e a)) = 0 := by
  rw [cubePolynomialDual_sub_eval]
  have hfullFun :
      (fun x : PerfectLeaf h → Bool =>
        MvPolynomial.eval₂ (RingHom.id R) (perfectInputValue (R := R) h x)
          (MvPolynomial.eval₂ C (sourceGenerators (perfectTree h))
            (MvPolynomial.monomial e a))) =
      (fun x => MvPolynomial.eval₂ (RingHom.id R)
        (perfectSourcePoint (R := R) h x) (MvPolynomial.monomial e a)) := by
    funext x
    exact perfectSource_eval_assoc h x (MvPolynomial.monomial e a)
  have hzeroFun :
      (fun x : PerfectLeaf h → Bool =>
        MvPolynomial.eval₂ (RingHom.id R) (perfectInputValue (R := R) h x)
          (MvPolynomial.eval₂ C sourceZero
            (MvPolynomial.monomial e a))) =
      (fun x => MvPolynomial.eval₂ (RingHom.id R)
        (perfectZeroPoint (R := R) h x) (MvPolynomial.monomial e a)) := by
    funext x
    exact perfectZero_eval_assoc h x (MvPolynomial.monomial e a)
  rw [hfullFun, hzeroFun]
  let xs := sourceExponentList e
  have hzero (x : PerfectLeaf h → Bool) (q : Port)
      (hq : Sum.inr q ∈ e.support) :
      MvPolynomial.eval₂ (RingHom.id R) (perfectZeroPoint (R := R) h x)
        (MvPolynomial.monomial e a) = 0 := by
    rw [perfectZero_monomial_eval]
    have hmem := sourceExponentList_mem e hq
    have hval : perfectZeroPoint (R := R) h x (Sum.inr q) = 0 := by
      cases q <;> simp [perfectZeroPoint, perfectPortValue]
    have hmap : (0 : R) ∈ (sourceExponentList e).map
        (perfectZeroPoint (R := R) h x) :=
      List.mem_map.mpr ⟨Sum.inr q, hmem, hval⟩
    have hprod : ((sourceExponentList e).map
        (perfectZeroPoint (R := R) h x)).prod = 0 := List.prod_eq_zero hmap
    simp [hprod]
  by_cases hroot : Sum.inr Port.root ∈ e.support
  · obtain ⟨before, after, hsplit⟩ :=
      sourceExponentList_split_of_mem e hroot
    have hterm (x : PerfectLeaf h → Bool) :
        MvPolynomial.eval₂ (RingHom.id R) (perfectSourcePoint (R := R) h x)
            (MvPolynomial.monomial e a) =
          a * (cubeRootMask (R := R) x *
            ((before ++ after).map (perfectSourcePoint (R := R) h x)).prod) := by
      rw [perfectSource_monomial_eval, hsplit, list_map_prod_split]
      simp [perfectSourcePoint, perfectPortValue]
    have hfullzero :
        cubeDual (R := R) (fun x =>
          MvPolynomial.eval₂ (RingHom.id R) (perfectSourcePoint (R := R) h x)
            (MvPolynomial.monomial e a)) = 0 := by
      rw [funext hterm]
      rw [cubeDual_smul]
      rw [cubeDual_rootMask_mul_eq_zero]
      simp
    have hzerodual :
        cubeDual (R := R) (fun x =>
          MvPolynomial.eval₂ (RingHom.id R) (perfectZeroPoint (R := R) h x)
            (MvPolynomial.monomial e a)) = 0 := by
      apply cubeDual_eq_zero_of_pointwise
      intro x
      exact hzero x Port.root hroot
    rw [hfullzero, hzerodual]
    ring
  · by_cases hport : ∃ q, Sum.inr q ∈ e.support
    · obtain ⟨q, hq⟩ := hport
      have hzerodual :
          cubeDual (R := R) (fun x =>
            MvPolynomial.eval₂ (RingHom.id R) (perfectZeroPoint (R := R) h x)
              (MvPolynomial.monomial e a)) = 0 := by
        apply cubeDual_eq_zero_of_pointwise
        intro x
        exact hzero x q hq
      cases q with
      | root => exact False.elim (hroot hq)
      | forward p =>
          have hmem := sourceExponentList_mem e hq
          obtain ⟨before, after, hsplit⟩ :=
            List.mem_iff_append.mp hmem
          have hfullzero :
              cubeDual (R := R) (fun x =>
                MvPolynomial.eval₂ (RingHom.id R)
                  (perfectSourcePoint (R := R) h x)
                  (MvPolynomial.monomial e a)) = 0 := by
            apply cubeDual_eq_zero_of_pointwise
            intro x
            rw [perfectSource_monomial_eval, hsplit, list_map_prod_split]
            simp [perfectSourcePoint, perfectPortValue]
          rw [hfullzero, hzerodual]
          ring
      | left p =>
          have hmem := sourceExponentList_mem e hq
          obtain ⟨before, after, hsplit⟩ :=
            List.mem_iff_append.mp hmem
          have hfullzero :
              cubeDual (R := R) (fun x =>
                MvPolynomial.eval₂ (RingHom.id R)
                  (perfectSourcePoint (R := R) h x)
                  (MvPolynomial.monomial e a)) = 0 := by
            apply cubeDual_eq_zero_of_pointwise
            intro x
            rw [perfectSource_monomial_eval, hsplit, list_map_prod_split]
            simp [perfectSourcePoint, perfectPortValue]
          rw [hfullzero, hzerodual]
          ring
      | right p =>
          have hmem := sourceExponentList_mem e hq
          obtain ⟨before, after, hsplit⟩ :=
            List.mem_iff_append.mp hmem
          have hfullzero :
              cubeDual (R := R) (fun x =>
                MvPolynomial.eval₂ (RingHom.id R)
                  (perfectSourcePoint (R := R) h x)
                  (MvPolynomial.monomial e a)) = 0 := by
            apply cubeDual_eq_zero_of_pointwise
            intro x
            rw [perfectSource_monomial_eval, hsplit, list_map_prod_split]
            simp [perfectSourcePoint, perfectPortValue]
          rw [hfullzero, hzerodual]
          ring
      | boolean p =>
          have hmem := sourceExponentList_mem e hq
          obtain ⟨before, after, hsplit⟩ :=
            List.mem_iff_append.mp hmem
          have hfullzero :
              cubeDual (R := R) (fun x =>
                MvPolynomial.eval₂ (RingHom.id R)
                  (perfectSourcePoint (R := R) h x)
                  (MvPolynomial.monomial e a)) = 0 := by
            apply cubeDual_eq_zero_of_pointwise
            intro x
            rw [perfectSource_monomial_eval, hsplit, list_map_prod_split]
            simp [perfectSourcePoint, perfectPortValue]
          rw [hfullzero, hzerodual]
          ring
      | leaf p =>
          by_cases hp : p.length = h
          · let ell : PerfectLeaf h := addressBitsAt h p hp
            obtain ⟨before, after, hsplit⟩ :=
              sourceExponentList_split_of_mem e hq
            have hlenAll : (sourceExponentList e).length ≤ h := by
              rw [sourceExponentList_length]
              omega
            have hlenRest : (before ++ after).length < h := by
              rw [hsplit, List.length_append] at hlenAll
              simp only [List.length_cons] at hlenAll
              simp [List.length_append]
              omega
            have hterm (x : PerfectLeaf h → Bool) :
                MvPolynomial.eval₂ (RingHom.id R)
                    (perfectSourcePoint (R := R) h x)
                    (MvPolynomial.monomial e a) =
                  a * ((1 - boolValue (R := R) (x ell)) *
                    ((before ++ after).map
                      (perfectSourcePoint (R := R) h x)).prod) := by
              rw [perfectSource_monomial_eval, hsplit, list_map_prod_split]
              simp [ell, perfectSourcePoint, perfectPortValue, hp]
            by_cases hbad : ∃ v ∈ before ++ after, ∃ r,
                v = Sum.inl r ∧ ell ∈ perfectAddressCylinder h r
            · obtain ⟨v, hv, r, rfl, hcontains⟩ := hbad
              obtain ⟨before', after', hsplit'⟩ :=
                List.mem_iff_append.mp hv
              have hfullzero :
                  cubeDual (R := R) (fun x =>
                    MvPolynomial.eval₂ (RingHom.id R)
                      (perfectSourcePoint (R := R) h x)
                      (MvPolynomial.monomial e a)) = 0 := by
                have hpoint (x : PerfectLeaf h → Bool) :
                    MvPolynomial.eval₂ (RingHom.id R)
                        (perfectSourcePoint (R := R) h x)
                        (MvPolynomial.monomial e a) = 0 := by
                  rw [hterm x, hsplit', list_map_prod_split]
                  simp only [perfectSourcePoint]
                  have hr : r.length ≤ h := by
                    by_contra hn
                    have hn' : h < r.length := by omega
                    simp [perfectAddressCylinder, Nat.not_le.mpr hn'] at hcontains
                  have hz := perfectInputValue_mul_leafUnit_eq_zero_of_mem
                    (R := R) h r hr ell x hcontains
                  calc
                    a * ((1 - boolValue (R := R) (x ell)) *
                        (perfectInputValue (R := R) h x r *
                          ((before' ++ after').map
                            (perfectSourcePoint (R := R) h x)).prod)) =
                        a * ((perfectInputValue (R := R) h x r *
                          (1 - boolValue (R := R) (x ell))) *
                          ((before' ++ after').map
                            (perfectSourcePoint (R := R) h x)).prod) := by ring
                    _ = 0 := by rw [hz]; simp
                exact cubeDual_eq_zero_of_pointwise _ hpoint
              rw [hfullzero, hzerodual]
              ring
            · have havoid : ∀ v ∈ before ++ after, ∀ r, v = Sum.inl r →
                  ell ∉ perfectAddressCylinder h r := by
                intro v hv r hvr
                intro hm
                exact hbad ⟨v, hv, r, hvr, hm⟩
              have hnotRoot : ∀ v ∈ before ++ after,
                  v ≠ Sum.inr Port.root := by
                intro v hv heq
                have hvlist : v ∈ sourceExponentList e := by
                  have hv' : v ∈ before ∨ v ∈ after :=
                    List.mem_append.mp hv
                  rw [hsplit]
                  simp only [List.mem_append, List.mem_cons]
                  rcases hv' with hvb | hva
                  · exact Or.inl hvb
                  · exact Or.inr (Or.inr hva)
                apply hroot
                rw [← heq]
                exact sourceExponentList_mem_support e hvlist
              have hfullzero :
                  cubeDual (R := R) (fun x =>
                    MvPolynomial.eval₂ (RingHom.id R)
                      (perfectSourcePoint (R := R) h x)
                      (MvPolynomial.monomial e a)) = 0 := by
                rw [funext hterm]
                rw [cubeDual_smul]
                exact (congrArg (fun z : R => a * z)
                  (perfectSource_leafUnit_list_term_dual_zero h ell
                    (before ++ after) hlenRest havoid hnotRoot)).trans
                      (by simp)
              rw [hfullzero, hzerodual]
              ring
          · have hfullzero :
                cubeDual (R := R) (fun x =>
                  MvPolynomial.eval₂ (RingHom.id R)
                    (perfectSourcePoint (R := R) h x)
                    (MvPolynomial.monomial e a)) = 0 := by
              apply cubeDual_eq_zero_of_pointwise
              intro x
              have hmem := sourceExponentList_mem e hq
              obtain ⟨before, after, hsplit⟩ :=
                List.mem_iff_append.mp hmem
              rw [perfectSource_monomial_eval, hsplit, list_map_prod_split]
              simp [perfectSourcePoint, perfectPortValue, hp]
            rw [hfullzero, hzerodual]
            ring
    · have hfullzero :
          cubeDual (R := R) (fun x =>
            MvPolynomial.eval₂ (RingHom.id R)
              (perfectSourcePoint (R := R) h x)
              (MvPolynomial.monomial e a)) =
          cubeDual (R := R) (fun x =>
            MvPolynomial.eval₂ (RingHom.id R)
              (perfectZeroPoint (R := R) h x)
              (MvPolynomial.monomial e a)) := by
        apply cubeDual_congr
        intro x
        rw [perfectSource_monomial_eval, perfectZero_monomial_eval]
        congr 1
        apply congrArg List.prod
        apply List.map_congr_left
        intro v hv
        cases v with
        | inl p => rfl
        | inr q =>
            exact False.elim (hport ⟨q, sourceExponentList_mem_support e hv⟩)
      rw [hfullzero]
      ring

/-- The complete perfect-tree lower bound for arbitrary source monomials,
including nonlinear placeholder products. -/
theorem perfectTree_certificate_degree_lower (h : ℕ)
    (c : MvPolynomial SourceIndex R) (hc : isCertificate (perfectTree h) c) :
    h + 1 ≤ c.totalDegree := by
  let L : MvPolynomial Address R →+ R := cubePolynomialDual (perfectInputValue h)
  have hone : L 1 ≠ 0 := by
    letI : Nonempty (PerfectLeaf h) := ⟨fun _ => false⟩
    have hL : L 1 = 1 := by
      letI : Nonempty (PerfectLeaf h) := ⟨fun _ => false⟩
      simpa [L, cubePolynomialDual, cubeDual, cubeMixedDifference] using
        (cubeDual_const_one (R := R) (α := PerfectLeaf h))
    rw [hL]
    norm_num
  have hann : ∀ (e : SourceIndex →₀ ℕ) (a : R),
      e.sum (fun _ k => k) < h + 1 →
      L (MvPolynomial.eval₂ C (sourceGenerators (perfectTree h))
            (MvPolynomial.monomial e a) -
          MvPolynomial.eval₂ C sourceZero (MvPolynomial.monomial e a)) = 0 := by
    intro e a he
    exact perfectTree_source_monomial_dual_zero h e a he
  exact certificate_degree_lower_of_monomial_dual (perfectTree h) (h + 1)
    L hone hann c hc

/-- The perfect-tree certificate lower bound is exactly its Strahler number. -/
theorem perfectTree_certificate_degree_lower_strahler (h : ℕ)
    (c : MvPolynomial SourceIndex R) (hc : isCertificate (perfectTree h) c) :
    strahler (perfectTree h) ≤ c.totalDegree := by
  rw [strahler_perfectTree]
  exact perfectTree_certificate_degree_lower h c hc

/-- Every certificate, including one with arbitrary nonlinear source terms, has
positive source degree. This is the height-zero endpoint of the perfect-tree
lower bound. -/
theorem perfectTree_certificate_degree_pos (h : ℕ)
    (c : MvPolynomial SourceIndex R) (hc : isCertificate (perfectTree h) c) :
    0 < c.totalDegree :=
  certificate_degree_pos (perfectTree h) c hc

/-- Consequently the claimed Strahler lower bound is established for the
height-zero perfect tree. -/
theorem perfectTree_leaf_lower (c : MvPolynomial SourceIndex R)
    (hc : isCertificate (perfectTree 0) c) :
    strahler (perfectTree 0) ≤ c.totalDegree := by
  rw [perfectTree, strahler]
  exact Nat.succ_le_iff.mpr (perfectTree_certificate_degree_pos (R := R) 0 c hc)

end AndTreeIPS


-- Source module: Assembly

set_option autoImplicit false

namespace AndTreeIPS

/-- A certificate transport for contraction at any valid address gives one
    for each structural pruning step. -/
theorem pruningStep_of_contract {R : Type} [Field R]
    (contractCertificate : ∀ (t : Tree) (p : Address) (side : Bool) (l r : Tree),
      subtree t p = some (.branch l r) →
      ∀ c : MvPolynomial SourceIndex R, isCertificate t c →
        ∃ c' : MvPolynomial SourceIndex R,
          isCertificate (contractAt t p side) c' ∧ c'.totalDegree ≤ c.totalDegree)
    {a b : Tree} (step : PruneStep a b)
    (c : MvPolynomial SourceIndex R) (hc : isCertificate a c) :
    ∃ c' : MvPolynomial SourceIndex R,
      isCertificate b c' ∧ c'.totalDegree ≤ c.totalDegree := by
  obtain ⟨p, side, l, r, hs, ht⟩ :=
    step.address_witness contractAt (by intros; rfl) (by intros; rfl) (by intros; rfl)
  obtain ⟨c', hc', hd⟩ := contractCertificate a p side l r hs c hc
  refine ⟨c', ?_, hd⟩
  simpa [ht] using hc'

/-- Final assembly conditional on both mathematical lower-bound obligations:
    valid-address contraction transport and perfect-tree lower bounds. -/
theorem exact_of_contract_perfect_lower {R : Type} [Field R]
    (contractCertificate : ∀ (t : Tree) (p : Address) (side : Bool) (l r : Tree),
      subtree t p = some (.branch l r) →
      ∀ c : MvPolynomial SourceIndex R, isCertificate t c →
        ∃ c' : MvPolynomial SourceIndex R,
          isCertificate (contractAt t p side) c' ∧ c'.totalDegree ≤ c.totalDegree)
    (perfectLower : ∀ (k : ℕ) (c : MvPolynomial SourceIndex R),
      isCertificate (ExampleTrees.perfectTree k) c → k + 1 ≤ c.totalDegree)
    (t : Tree) : exactStrahlerDegree (R := R) t :=
  exact_of_prune_and_perfect_lower (pruningStep_of_contract contractCertificate)
    perfectLower t

theorem examplePerfect_eq_perfectTree (k : ℕ) :
    ExampleTrees.perfectTree k = perfectTree k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ExampleTrees.perfectTree, perfectTree, ih]

/-- The general exact-degree result follows from degree-preserving transport
    for a valid contraction; the perfect-tree lower bound is already proved. -/
theorem exact_of_contract {R : Type} [Field R]
    (contractCertificate : ∀ (t : Tree) (p : Address) (side : Bool) (l r : Tree),
      subtree t p = some (.branch l r) →
      ∀ c : MvPolynomial SourceIndex R, isCertificate t c →
        ∃ c' : MvPolynomial SourceIndex R,
          isCertificate (contractAt t p side) c' ∧ c'.totalDegree ≤ c.totalDegree)
    (t : Tree) : exactStrahlerDegree (R := R) t := by
  apply exact_of_contract_perfect_lower contractCertificate
  intro k c hc
  apply perfectTree_certificate_degree_lower (R := R) k c
  simpa only [examplePerfect_eq_perfectTree] using hc

end AndTreeIPS


-- Source module: ContractGeneral

set_option autoImplicit false
set_option maxHeartbeats 200000
namespace AndTreeIPS

open MvPolynomial

variable {R : Type} [Field R]

def unprefixPort : Port → Option (Bool × Port)
  | .root => none
  | .leaf [] => none
  | .leaf (b :: p) => some (b, .leaf p)
  | .forward [] => none
  | .forward (b :: p) => some (b, .forward p)
  | .left [] => none
  | .left (b :: p) => some (b, .left p)
  | .right [] => none
  | .right (b :: p) => some (b, .right p)
  | .boolean [] => none
  | .boolean (b :: p) => some (b, .boolean p)

theorem unprefixPort_spec (q : Port) (b : Bool) (tail : Port)
    (h : unprefixPort q = some (b, tail)) :
    q = contextPrefixPort b tail := by
  cases q with
  | root => simp [unprefixPort] at h
  | leaf p => cases p with
    | nil => simp [unprefixPort] at h
    | cons c p =>
        simp [unprefixPort] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
  | forward p => cases p with
    | nil => simp [unprefixPort] at h
    | cons c p =>
        simp [unprefixPort] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
  | left p => cases p with
    | nil => simp [unprefixPort] at h
    | cons c p =>
        simp [unprefixPort] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
  | right p => cases p with
    | nil => simp [unprefixPort] at h
    | cons c p =>
        simp [unprefixPort] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
  | boolean p => cases p with
    | nil => simp [unprefixPort] at h
    | cons c p =>
        simp [unprefixPort] at h
        rcases h with ⟨rfl, rfl⟩
        rfl

theorem contract_generators_localPort (b : Bool) (p : Address) (side : Bool)
    (l r : Tree) (q : Port) (h : unprefixPort q = none) :
    eval₂ C (sourceGenerators (R := R)
        (contractAt (.branch l r) (b :: p) side))
        (contractSource (R := R) (b :: p) side (.inr q)) =
      eval₂ C (contractInput (R := R) (b :: p) side)
        (sourceGenerators (R := R) (.branch l r) (.inr q)) := by
  cases q with
  | root => exact contract_generators_ancestor_root l r b p side
  | leaf a => cases a with
    | nil => exact contract_generators_ancestor_leaf l r b p side
    | cons c a => simp [unprefixPort] at h
  | forward a => cases a with
    | nil => exact contract_generators_ancestor_forward l r b p side
    | cons c a => simp [unprefixPort] at h
  | left a => cases a with
    | nil => exact contract_generators_ancestor_left l r b p side
    | cons c a => simp [unprefixPort] at h
  | right a => cases a with
    | nil => exact contract_generators_ancestor_right l r b p side
    | cons c a => simp [unprefixPort] at h
  | boolean a => cases a with
    | nil => exact contract_generators_ancestor_boolean l r b p side
    | cons c a => simp [unprefixPort] at h


theorem contract_generators_branch_step (left right : Tree) (p : Address)
    (side b : Bool) (l r : Tree)
    (hs : subtree (if b then right else left) p = some (.branch l r))
    (ih : ∀ v : SourceIndex,
      eval₂ C (sourceGenerators (R := R)
          (contractAt (if b then right else left) p side))
          (contractSource (R := R) p side v) =
        eval₂ C (contractInput (R := R) p side)
          (sourceGenerators (R := R) (if b then right else left) v))
    (v : SourceIndex) :
    eval₂ C (sourceGenerators (R := R)
        (contractAt (.branch left right) (b :: p) side))
        (contractSource (R := R) (b :: p) side v) =
      eval₂ C (contractInput (R := R) (b :: p) side)
        (sourceGenerators (R := R) (.branch left right) v) := by
  cases b with
  | false =>
      cases v with
      | inl a =>
          exact contract_generators_input (R := R) (.branch left right)
            (false :: p) side a
      | inr q =>
          cases hq : unprefixPort q with
          | none =>
              exact contract_generators_localPort (R := R)
                false p side left right q hq
          | some pair =>
              rcases pair with ⟨c, tail⟩
              have hdecomp := unprefixPort_spec q c tail hq
              have htail : tail ≠ .root := by
                intro ht
                subst tail
                rw [hdecomp] at hq
                cases c <;> simp [unprefixPort, contextPrefixPort] at hq
              by_cases hc : c = false
              · subst c
                rw [hdecomp]
                exact contract_generators_prefix_from_child (R := R)
                  false p side left right (contractAt left p side) (.inr tail)
                  (by simpa using htail) (ih (.inr tail))
              · rw [hdecomp]
                exact contract_generators_sibling_prefix (R := R)
                  false c p side left right (contractAt left p side) tail hc htail
  | true =>
      cases v with
      | inl a =>
          exact contract_generators_input (R := R) (.branch left right)
            (true :: p) side a
      | inr q =>
          cases hq : unprefixPort q with
          | none =>
              exact contract_generators_localPort (R := R)
                true p side left right q hq
          | some pair =>
              rcases pair with ⟨c, tail⟩
              have hdecomp := unprefixPort_spec q c tail hq
              have htail : tail ≠ .root := by
                intro ht
                subst tail
                rw [hdecomp] at hq
                cases c <;> simp [unprefixPort, contextPrefixPort] at hq
              by_cases hc : c = true
              · subst c
                rw [hdecomp]
                exact contract_generators_prefix_from_child (R := R)
                  true p side right left (contractAt right p side) (.inr tail)
                  (by simpa using htail) (ih (.inr tail))
              · rw [hdecomp]
                exact contract_generators_sibling_prefix (R := R)
                  true c p side right left (contractAt right p side) tail hc htail

theorem contract_generators (t : Tree) (p : Address) (side : Bool)
    (l r : Tree) (hs : subtree t p = some (.branch l r)) (v : SourceIndex) :
    eval₂ C (sourceGenerators (R := R) (contractAt t p side))
        (contractSource (R := R) p side v) =
      eval₂ C (contractInput (R := R) p side) (sourceGenerators (R := R) t v) := by
  induction p generalizing t side l r v with
  | nil =>
      cases t with
      | leaf => simp [subtree] at hs
      | branch a d =>
          simp only [subtree, Option.some.injEq] at hs
          cases hs
          have hsource : contractSource (R := R) [] side = pruneSource side := by
            funext w
            rfl
          have hinput : contractInput (R := R) [] side = pruneInput side := by
            funext a
            rfl
          simpa [contractAt, hsource, hinput] using
            (prune_generators (R := R) side l r v)
  | cons b p ih =>
      cases t with
      | leaf => simp [subtree] at hs
      | branch left right =>
          have hsub : subtree (if b then right else left) p =
              some (.branch l r) := by
            cases b <;> simpa [subtree] using hs
          have ihChild :
              ∀ w : SourceIndex,
                eval₂ C (sourceGenerators (R := R)
                    (contractAt (if b then right else left) p side))
                    (contractSource (R := R) p side w) =
                  eval₂ C (contractInput (R := R) p side)
                    (sourceGenerators (R := R) (if b then right else left) w) := by
            intro w
            cases b with
            | false => exact ih left side l r hsub w
            | true => exact ih right side l r hsub w
          exact contract_generators_branch_step left right p side b l r hsub ihChild v

theorem contract_certificate (t : Tree) (p : Address) (side : Bool)
    (l r : Tree) (hs : subtree t p = some (.branch l r))
    (c : MvPolynomial SourceIndex R) (hc : isCertificate t c) :
    isCertificate (contractAt t p side)
      (eval₂ C (contractSource (R := R) p side) c) ∧
    (eval₂ C (contractSource (R := R) p side) c).totalDegree ≤ c.totalDegree := by
  constructor
  · exact certificate_transport t (contractAt t p side)
      (contractSource (R := R) p side) (contractInput (R := R) p side)
      (contract_zero (R := R) p side)
      (contract_generators (R := R) t p side l r hs) c hc
  · exact substitution_totalDegree_le (contractSource (R := R) p side)
      (contractSource_degree (R := R) p side) c

end AndTreeIPS


namespace AndTreeIPS
open MvPolynomial
theorem standard_and_tree_ips_degree_eq_strahler {R : Type} [Field R] (t : Tree) :
    exactStrahlerDegree (R := R) t := by
  apply exact_of_contract
  intro t p side l r hs c hc
  exact ⟨eval₂ C (contractSource (R := R) p side) c,
    contract_certificate t p side l r hs c hc⟩
end AndTreeIPS

theorem solution {K : Type} [Field K] (t : AndTreeIPS.Tree) :
    AndTreeIPS.exactStrahlerDegree (R := K) t :=
  AndTreeIPS.standard_and_tree_ips_degree_eq_strahler t
