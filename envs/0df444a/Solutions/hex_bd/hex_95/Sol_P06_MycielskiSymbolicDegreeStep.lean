-- Prove2me | solution 1 for P06_MycielskiSymbolicDegreeStep
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T17:06:14.933011+00:00
-- url     : https://prove2.me/submissions/824ddc17-9117-4853-8a2c-66ec1193d251

import Definitions.hex_4e.hex_eb.Def_P06_MycielskiSymbolicDegreeStepModel
import Theorems.hex_d9.hex_3f.Thm_P06_ActualMycielskiSlotStepResult

set_option autoImplicit false
noncomputable section
namespace Mycielski.SymbolicDegreeStep
open P06ActualMycielskiSlotStep

theorem symbolicClauseLift_native {V E : Type} (q : Nat) (w : Nat → P)
    (x y : V → Nat → P) (left right : E → V) (a : Nat) (i : Slot V E q) :
    symbolicClauseLift q w x y left right (nativeSources q w x y left right) a i =
      newClauseLift q w x y left right (guardPrefix w) a i := by
  cases i <;> rfl

theorem symbolicClauseLift_zero {V E : Type} (q : Nat) (w : Nat → P)
    (x y : V → Nat → P) (left right : E → V) (a : Nat) (i : Slot V E q) :
    symbolicClauseLift q w x y left right (zeroSources q) a i = 0 := by
  cases i <;> simp [symbolicClauseLift, zeroSources, rowCoverageLift, edgeLift]

/-- Holding the old coefficient polynomials fixed, source-zero specializes
the composed expression to zero. -/
theorem symbolicCertificate_zero {V E : Type} [Fintype V] [Fintype E]
    (q : Nat) (w : Nat → P) (x y : V → Nat → P) (left right : E → V)
    (Q : Nat → Slot V E q → P) :
    symbolicCertificate q w x y left right (zeroSources q) 0 Q = 0 := by
  simp [symbolicCertificate, composedCertificate, symbolicClauseLift_zero]

/-- The native specialization uses the actual graph-source clauses and the
previously proved one-step identity. The old certificate remains a premise. -/
theorem symbolicCertificate_native {V E : Type} [Fintype V] [Fintype E]
    (q : Nat) (w : Nat → P) (x y : V → Nat → P) (left right : E → V)
    (Q : Nat → Slot V E q → P)
    (oldCertificate : ∀ a ∈ Finset.range (q + 1),
      (∑ i : Slot V E q, Q a i * oldClause q x y left right a i) = 1) :
    symbolicCertificate q w x y left right (nativeSources q w x y left right)
      (apexCoverage (q + 1) w) Q = 1 := by
  unfold symbolicCertificate
  have hLift : symbolicClauseLift q w x y left right (nativeSources q w x y left right) =
      newClauseLift q w x y left right (guardPrefix w) := by
    funext a i
    exact symbolicClauseLift_native q w x y left right a i
  rw [hLift]
  exact (P06_ActualMycielskiSlotStepResult w x y left right Q oldCertificate).2.1

private theorem addDegree {p q : P} {a b : Nat}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) :
    (p + q).totalDegree ≤ max a b :=
  (MvPolynomial.totalDegree_add p q).trans (max_le_max hp hq)

private theorem mulDegree {p q : P} {a b : Nat}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) :
    (p * q).totalDegree ≤ a + b :=
  (MvPolynomial.totalDegree_mul p q).trans (Nat.add_le_add hp hq)

private theorem oneAddDegree {p : P} {a : Nat} (hp : p.totalDegree ≤ a) :
    (1 + p).totalDegree ≤ a := by
  simpa using addDegree (p := (1 : P)) (q := p) (a := 0) (by simp) hp

private theorem guardPrefixDegree (w : Nat → P) (hw : ∀ a, (w a).totalDegree ≤ 1)
    (a : Nat) : (guardPrefix w a).totalDegree ≤ a := by
  unfold guardPrefix
  calc
    _ ≤ ∑ i ∈ Finset.range a, 1 := by
      apply (MvPolynomial.totalDegree_finsetProd _ _).trans
      apply Finset.sum_le_sum
      intro i hi
      exact oneAddDegree (hw i)
    _ = a := by simp

private theorem rowJDegree (ys : List P) (hy : ∀ y ∈ ys, y.totalDegree ≤ 1) :
    (rowJ ys).totalDegree ≤ ys.length := by
  induction ys with
  | nil => simp [rowJ]
  | cons y ys ih =>
      have hy0 := hy y (by simp)
      have hys : ∀ z ∈ ys, z.totalDegree ≤ 1 := by
        intro z hz
        exact hy z (by simp [hz])
      have h := mulDegree (oneAddDegree hy0) (ih hys)
      change ((1 + y) * rowJ ys).totalDegree ≤ ys.length + 1
      simpa [Nat.add_comm] using h

private theorem rowBaseDegree (pairs : List (P × P))
    (hp : ∀ p ∈ pairs, p.1.totalDegree ≤ 1) :
    (rowBase pairs).totalDegree ≤ pairs.length := by
  induction pairs with
  | nil => simp [rowBase]
  | cons p ps ih =>
      have hp0 := hp p (by simp)
      have hps : ∀ v ∈ ps, v.1.totalDegree ≤ 1 := by
        intro v hv
        exact hp v (by simp [hv])
      have h := mulDegree (oneAddDegree hp0) (ih hps)
      change ((1 + p.1) * rowBase ps).totalDegree ≤ ps.length + 1
      simpa [Nat.add_comm] using h

private theorem rowKDegree (s : P) (hs : s.totalDegree ≤ 1) (ys : List P)
    (hy : ∀ y ∈ ys, y.totalDegree ≤ 1) :
    (rowK s ys).totalDegree ≤ 2 * ys.length - 1 := by
  induction ys with
  | nil => simp [rowK]
  | cons y ys ih =>
      have hy0 := hy y (by simp)
      have hys : ∀ z ∈ ys, z.totalDegree ≤ 1 := by
        intro z hz
        exact hy z (by simp [hz])
      cases ys with
      | nil => simpa [rowK, rowJ] using hy0
      | cons z zs =>
          have hJ := rowJDegree (z :: zs) hys
          have hK := ih hys
          have hfirst := mulDegree hy0 hJ
          have hfactor := oneAddDegree (mulDegree hs hy0)
          have hsecond := mulDegree hfactor hK
          have hsum := addDegree hfirst hsecond
          change (y * rowJ (z :: zs) + (1 + s * y) * rowK s (z :: zs)).totalDegree ≤
            2 * (List.length (y :: z :: zs)) - 1
          simp only [List.length_cons] at hsum ⊢
          omega

/-- The formal source lift specializes to the published actual clause lift and
is zero when all sources are zero. Under linear input/source channels, every
chart lift has degree at most 3q+2 when q≥2 and a≤q. -/
theorem symbolicClauseLift_degree {V E : Type} {q : Nat} (hq : 2 ≤ q)
    (w : Nat → P) (x y : V → Nat → P) (left right : E → V)
    (src : Sources V E q) (hw : ∀ a, (w a).totalDegree ≤ 1)
    (hx : ∀ v a, (x v a).totalDegree ≤ 1)
    (hy : ∀ v a, (y v a).totalDegree ≤ 1) (hsrc : src.Linear)
    (a : Nat) (ha : a ≤ q) (i : Slot V E q) :
    (symbolicClauseLift q w x y left right src a i).totalDegree ≤ 3 * q + 2 := by
  rcases hsrc with ⟨hA, hB, hC, hb, hsb, hbs, haa⟩
  have hguard := guardPrefixDegree w hw a
  cases i with
  | inl v =>
      let pairs := rowPairs q x y a v
      have hpairs : ∀ p ∈ pairs, p.1.totalDegree ≤ 1 ∧ p.2.totalDegree ≤ 1 := by
        intro p hp
        rcases List.mem_ofFn.mp hp with ⟨c, rfl⟩
        exact ⟨hx v (skipColor a c), hy v (skipColor a c)⟩
      have hF : (rowBase pairs).totalDegree ≤ q := by
        have h := rowBaseDegree pairs (fun p hp => (hpairs p hp).1)
        simpa [pairs, rowPairs] using h
      have hys : ∀ z ∈ pairs.map Prod.snd, z.totalDegree ≤ 1 := by
        intro z hz
        rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
        exact (hpairs p hp).2
      have hJ : (rowJ (pairs.map Prod.snd)).totalDegree ≤ q := by
        have h := rowJDegree (pairs.map Prod.snd) hys
        simpa [pairs, rowPairs] using h
      have hK : (rowK (x v a) (pairs.map Prod.snd)).totalDegree ≤ 2 * q - 1 := by
        have h := rowKDegree (x v a) (hx v a) (pairs.map Prod.snd) hys
        simpa [pairs, rowPairs] using h
      have hKJ := addDegree hK hJ
      have hKJ' : (rowK (x v a) (pairs.map Prod.snd) +
          rowJ (pairs.map Prod.snd)).totalDegree ≤ 2 * q - 1 := by omega
      have ht1 := mulDegree (mulDegree (hw a) (hA a v)) hKJ'
      have ht2 := mulDegree (mulDegree (mulDegree (hw a) (hx v a)) hF) (hB a v)
      have ht3 := mulDegree (mulDegree (mulDegree (hx v a) hF) hJ) (hC a v)
      have hrow := addDegree (addDegree ht1 ht2) ht3
      have hfull := mulDegree hguard hrow
      change (rowCoverageLift (guardPrefix w a) (w a) (x v a) (rowBase pairs)
        (rowK (x v a) (pairs.map Prod.snd)) (rowJ (pairs.map Prod.snd))
        (src.rowBase a v) (src.rowShadow a v) (src.rowApex a v)).totalDegree ≤ 3 * q + 2
      dsimp [rowCoverageLift]
      omega
  | inr ec =>
      rcases ec with ⟨e, c⟩
      have hf1 := oneAddDegree (hx (left e) (skipColor a c))
      have hf2 := oneAddDegree (hx (right e) (skipColor a c))
      have ht1 := hb a e c
      have ht2 := mulDegree (mulDegree (hx (left e) a) hf1) (hsb a e c)
      have ht3 := mulDegree (mulDegree (hx (right e) a) hf2) (hbs a e c)
      have ht4 := mulDegree (mulDegree (mulDegree (mulDegree
        (hy (left e) (skipColor a c)) (hy (right e) (skipColor a c))) hf1) hf2)
        (haa a e c)
      have hedge := addDegree (addDegree (addDegree ht1 ht2) ht3) ht4
      have hapex := mulDegree (hw a) hguard
      have hfull := mulDegree hapex hedge
      change (apexGuard w a * edgeLift (src.edgeBase a e c)
        (src.edgeShadowBase a e c) (src.edgeBaseShadow a e c) (src.edgeApex a e c)
        (x (left e) (skipColor a c)) (y (left e) (skipColor a c))
        (x (right e) (skipColor a c)) (y (right e) (skipColor a c))
        (x (left e) a) (x (right e) a)).totalDegree ≤ 3 * q + 2
      dsimp [apexGuard, edgeLift]
      omega

theorem symbolicCertificate_degree {V E : Type} [Fintype V] [Fintype E]
    {q : Nat} (hq : 2 ≤ q) (w : Nat → P) (x y : V → Nat → P)
    (left right : E → V) (src : Sources V E q)
    (hw : ∀ a, (w a).totalDegree ≤ 1)
    (hx : ∀ v a, (x v a).totalDegree ≤ 1)
    (hy : ∀ v a, (y v a).totalDegree ≤ 1) (hsrc : src.Linear)
    (apexSource : P) (hApex : apexSource.totalDegree ≤ 1)
    (Q : Nat → Slot V E q → P) (D : Nat)
    (hQ : ∀ a, a ≤ q → ∀ i, (Q a i).totalDegree ≤ D) :
    (composedCertificate (q := q + 1) apexSource Q
      (symbolicClauseLift q w x y left right src)).totalDegree ≤ D + 3 * q + 2 := by
  have hsum : (∑ a ∈ Finset.range (q + 1), ∑ i : Slot V E q,
      Q a i * symbolicClauseLift q w x y left right src a i).totalDegree ≤ D + 3 * q + 2 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro a ha
    have ha' : a ≤ q := by simpa using Finset.mem_range.mp ha
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i hi
    have h := mulDegree (hQ a ha' i)
      (symbolicClauseLift_degree hq w x y left right src hw hx hy hsrc a ha' i)
    omega
  have h := addDegree hApex hsum
  change (apexSource + ∑ a ∈ Finset.range (q + 1), ∑ i : Slot V E q,
    Q a i * symbolicClauseLift q w x y left right src a i).totalDegree ≤ D + 3 * q + 2
  omega

/-- The conditional local degree recurrence uses the degree bound of the
already-recolored old coefficient polynomials; no substitution bound is
assumed to have been proved here. -/
theorem symbolicCertificate_degree_step {V E : Type} [Fintype V] [Fintype E]
    {q : Nat} (hq : 2 ≤ q) (w : Nat → P) (x y : V → Nat → P)
    (left right : E → V) (src : Sources V E q)
    (hw : ∀ a, (w a).totalDegree ≤ 1)
    (hx : ∀ v a, (x v a).totalDegree ≤ 1)
    (hy : ∀ v a, (y v a).totalDegree ≤ 1) (hsrc : src.Linear)
    (apexSource : P) (hApex : apexSource.totalDegree ≤ 1)
    (Q : Nat → Slot V E q → P) (d : Nat)
    (hQ : ∀ a, a ≤ q → ∀ i, (Q a i).totalDegree ≤ 3 * (d - 1)) :
    (symbolicCertificate q w x y left right src apexSource Q).totalDegree ≤
      3 * (d - 1) + 3 * q + 2 := by
  exact symbolicCertificate_degree hq w x y left right src hw hx hy hsrc apexSource
    hApex Q (3 * (d - 1)) hQ


end Mycielski.SymbolicDegreeStep

open P06ActualMycielskiSlotStep Mycielski.SymbolicDegreeStep

theorem solution {V E : Type} [Fintype V] [Fintype E]
    {q : Nat} (hq : 2 ≤ q) (w : Nat → P) (x y : V → Nat → P)
    (left right : E → V) (src : Sources V E q)
    (hw : ∀ a, (w a).totalDegree ≤ 1)
    (hx : ∀ v a, (x v a).totalDegree ≤ 1)
    (hy : ∀ v a, (y v a).totalDegree ≤ 1) (hsrc : src.Linear)
    (apexSource : P) (hApex : apexSource.totalDegree ≤ 1)
    (Q : Nat → Slot V E q → P) (d : Nat)
    (hQ : ∀ a, a ≤ q → ∀ i, (Q a i).totalDegree ≤ 3 * (d - 1))
    (oldCertificate : ∀ a ∈ Finset.range (q + 1),
      (∑ i : Slot V E q, Q a i * oldClause q x y left right a i) = 1) :
    symbolicCertificate q w x y left right (zeroSources q) 0 Q = 0 ∧
    symbolicCertificate q w x y left right (nativeSources q w x y left right)
      (apexCoverage (q + 1) w) Q = 1 ∧
    (symbolicCertificate q w x y left right src apexSource Q).totalDegree ≤
      3 * (d - 1) + 3 * q + 2  := by
  exact ⟨symbolicCertificate_zero q w x y left right Q,
    symbolicCertificate_native q w x y left right Q oldCertificate,
    symbolicCertificate_degree_step hq w x y left right src hw hx hy hsrc apexSource
      hApex Q d hQ⟩

#print axioms solution
