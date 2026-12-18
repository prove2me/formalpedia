-- Prove2me | solution 1 for P06_ConstructedCNFPullbackSize
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T07:11:29.83126+00:00
-- url     : https://prove2.me/submissions/790d320d-a65b-4d7f-8723-96b3a235c93b

import Definitions.hex_a4.hex_95.Def_P06CNFPullbackAtomic

namespace BooleanLift

open scoped BigOperators

open MvPolynomial


abbrev SourceVars (n : ℕ) := Sum (Vars n) (Vars n)

variable {n : ℕ}

noncomputable section


def sourceZeroMap : SourceVars n → Poly (Vars n) := Sum.elim (X ·) (fun _ => 0)

def sourceBooleanMap : SourceVars n → Poly (Vars n) :=
  Sum.elim (X ·) booleanGenerator

end
end BooleanLift

namespace P06TwoTreeCircuit

namespace Instruction

end Instruction

namespace OrderedProgram

theorem run_substitute_prefix {σ τ C R : Type} [CommSemiring C] [CommSemiring R]
    {r m : ℕ} (replacements : OrderedProgram τ C r) (outputs : σ → Fin r)
    (source : OrderedProgram σ C m) (coeff : C →+* R) (ρ : τ → R) :
    ∀ i : Fin r,
      run (substituteProgram replacements outputs source) coeff ρ
        (Fin.castAdd m i) = run replacements coeff ρ i := by
  induction source with
  | nil => intro i; simp [substituteProgram]
  | @snoc k source op ih =>
      intro i
      have hidx : Fin.castAdd (k + 1) i = (Fin.castAdd k i).castSucc := by
        apply Fin.ext
        rfl
      rw [hidx]
      simp [substituteProgram, run, Fin.lastCases_castSucc, ih]

theorem run_substitute {σ τ C R : Type} [CommSemiring C] [CommSemiring R]
    {r m : ℕ} (replacements : OrderedProgram τ C r) (outputs : σ → Fin r)
    (source : OrderedProgram σ C m) (coeff : C →+* R) (ρ : τ → R) :
    ∀ i : Fin m,
      run (substituteProgram replacements outputs source) coeff ρ
        (Fin.natAdd r i) =
      run source coeff (fun s => run replacements coeff ρ (outputs s)) i := by
  induction source with
  | nil => intro i; exact Fin.elim0 i
  | @snoc k source op ih =>
      intro i
      refine Fin.lastCases ?last ?cast i
      · cases op with
        | input s =>
            simp [substituteProgram, substituteInstruction, run,
              run_substitute_prefix]
        | wire a =>
            simp [substituteProgram, substituteInstruction, run, Fin.natAdd_last, ih]
        | constant c =>
            simp [substituteProgram, substituteInstruction, run, Fin.natAdd_last]
        | add a b =>
            simp [substituteProgram, substituteInstruction, run, Fin.natAdd_last, ih]
        | mul a b =>
            simp [substituteProgram, substituteInstruction, run, Fin.natAdd_last, ih]
      · intro j
        simp only [substituteProgram, substituteInstruction, run, Fin.natAdd_castSucc,
          Fin.lastCases_castSucc, ih]

theorem run_append {σ C R : Type} [CommSemiring C] [CommSemiring R]
    {n m : ℕ} (p : OrderedProgram σ C n) (q : OrderedProgram σ C m)
    (coeff : C →+* R) (ρ : σ → R) :
    ∀ i : Fin m,
      run (append p q) coeff ρ (Fin.natAdd n i) = run q coeff ρ i := by
  induction q with
  | nil => intro i; exact Fin.elim0 i
  | @snoc k q op ih =>
      intro i
      refine Fin.lastCases ?last ?cast i
      · cases op <;>
          simp [append, run, Instruction.shift, Fin.natAdd_last, ih]
      · intro j
        cases op <;>
          simp only [append, run, Instruction.shift, Fin.natAdd_castSucc,
            Fin.lastCases_castSucc, ih]

theorem run_append_prefix {σ C R : Type} [CommSemiring C] [CommSemiring R]
    {n m : ℕ} (p : OrderedProgram σ C n) (q : OrderedProgram σ C m)
    (coeff : C →+* R) (ρ : σ → R) :
    ∀ i : Fin n,
      run (append p q) coeff ρ (Fin.castAdd m i) = run p coeff ρ i := by
  induction q with
  | nil => intro i; simp [append]
  | @snoc k q op ih =>
      intro i
      have hidx : Fin.castAdd (k + 1) i = (Fin.castAdd k i).castSucc := by
        apply Fin.ext
        rfl
      rw [hidx]
      simp [append, run, Fin.lastCases_castSucc, ih]

end OrderedProgram

namespace FiniteDAG

end FiniteDAG

def familyNodeCount {τ C : Type} :
    (k : ℕ) → (Fin k → FiniteDAG τ C) → ℕ
  | 0, _ => 0
  | k + 1, family =>
      familyNodeCount k (fun i => family i.castSucc) +
        (family (Fin.last k)).size

theorem packFamily_size {τ C : Type} (k : ℕ) (family : Fin k → FiniteDAG τ C) :
    (packFamily k family).size = familyNodeCount k family := by
  induction k with
  | zero => rfl
  | succ k ih => simp [packFamily, familyNodeCount, ih]

theorem packFamily_eval {τ C R : Type} [CommSemiring C] [CommSemiring R]
    (k : ℕ) (family : Fin k → FiniteDAG τ C) (coeff : C →+* R) (ρ : τ → R) :
    ∀ i : Fin k,
      OrderedProgram.run (packFamily k family).nodes coeff ρ
        ((packFamily k family).output i) =
      FiniteDAG.eval (family i) coeff ρ := by
  induction k generalizing coeff ρ with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
      intro i
      refine Fin.lastCases ?last ?cast i
      · simp only [packFamily, Fin.lastCases_last]
        exact OrderedProgram.run_append
          (packFamily k (fun i => family i.castSucc)).nodes
          (family (Fin.last k)).nodes coeff ρ (family (Fin.last k)).output
      · intro j
        simp only [packFamily, Fin.lastCases_castSucc]
        rw [OrderedProgram.run_append_prefix]
        exact ih (fun i => family i.castSucc) coeff ρ j

end P06TwoTreeCircuit

namespace P06CNFPullback

noncomputable section

private theorem add_self_poly {α : Type*} (p : Poly α) : p + p = 0 := by
  have htwoK : (2 : K) = 0 := by decide
  have htwo : (2 : Poly α) = 0 := by
    change MvPolynomial.C (2 : K) = 0
    rw [htwoK]
    exact map_zero _
  calc
    p + p = (2 : Poly α) * p := by ring
    _ = 0 := by rw [htwo]; simp

private theorem add_sq_poly {α : Type*} (p q : Poly α) :
    (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
  calc
    (p + q) ^ 2 = p ^ 2 + (p * q + p * q) + q ^ 2 := by ring
    _ = p ^ 2 + q ^ 2 := by rw [add_self_poly]; simp

/-- Number of summands generated by distributing a list of finite XOR sums. -/
def expansionTermCount (choices : List ℕ) : ℕ := choices.prod

/-- At most `w` expanded factors, each with at most `s+1` terms, produce
at most `(s+1)^w` product summands. -/
theorem expansion_term_count_bound (s w : ℕ) (choices : List ℕ)
    (hsize : ∀ k ∈ choices, k ≤ s + 1) (hlen : choices.length ≤ w) :
    expansionTermCount choices ≤ (s + 1) ^ w := by
  have hprod : choices.prod ≤ (s + 1) ^ choices.length := by
    have hlemma : ∀ xs : List ℕ, (∀ k ∈ xs, k ≤ s + 1) →
        xs.prod ≤ (s + 1) ^ xs.length := by
      intro xs
      induction xs with
      | nil =>
          intro _
          simp
      | cons k ks ih =>
          intro hxs
          have hk := hxs k (by simp)
          have htail : ∀ j ∈ ks, j ≤ s + 1 := by
            intro j hj
            exact hxs j (by simp [hj])
          have hks := ih htail
          simp only [List.prod_cons, List.length_cons]
          calc
            k * ks.prod ≤ (s + 1) * ((s + 1) ^ ks.length) :=
              Nat.mul_le_mul hk hks
            _ = ((s + 1) ^ ks.length) * (s + 1) := Nat.mul_comm _ _
            _ = (s + 1) ^ (ks.length + 1) := by rw [Nat.pow_succ]
    exact hlemma choices hsize
  exact hprod.trans (Nat.pow_le_pow_right (by omega) hlen)

/-- A multilinear polynomial vanishing on the entire Boolean cube is zero. -/
theorem multilinear_zero_of_boolean_eval {n : ℕ} (p : Poly (Fin n))
    (hdeg : ∀ i, p.degreeOf i ≤ 1)
    (heval : ∀ a : Fin n → K, MvPolynomial.eval a p = 0) :
    p = 0 := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset
    p (fun _ : Fin n => Finset.univ)
  · intro i
    simpa using hdeg i
  · intro a ha
    exact heval a

/-- Maximum total exponent contributed by the `Y` slots in a source polynomial. -/
def sourceYDegree {n m : ℕ} (p : Poly (Sum (Fin n) (Fin m))) : ℕ :=
  p.support.sup fun e => ∑ j : Fin m, e (Sum.inr j)

/-- Split a source monomial's total exponent into its `x` and `Y` parts. -/
theorem sourceExponent_split {n m : ℕ}
    (e : Sum (Fin n) (Fin m) →₀ ℕ) :
    e.sum (fun _ k => k) =
      (∑ i : Fin n, e (Sum.inl i)) + (∑ j : Fin m, e (Sum.inr j)) := by
  classical
  rw [Finsupp.sum_fintype, Fintype.sum_sum_type] <;> simp

/-- Degree of a substituted monomial with unit-degree `x` slots and
`H`-degree `Y` slots. -/
theorem aeval_monomial_degree_bound {n m : ℕ} {α : Type*}
    (x : Fin n → Poly α) (y : Fin m → Poly α) (H : ℕ)
    (hx : ∀ i, (x i).totalDegree ≤ 1)
    (hy : ∀ j, (y j).totalDegree ≤ H)
    (e : Sum (Fin n) (Fin m) →₀ ℕ) (c : K) :
    (MvPolynomial.aeval (Sum.elim x y) (MvPolynomial.monomial e c)).totalDegree ≤
      (∑ i : Fin n, e (Sum.inl i)) +
        H * (∑ j : Fin m, e (Sum.inr j)) := by
  classical
  let wt : Sum (Fin n) (Fin m) → ℕ :=
    Sum.elim (fun _ => 1) (fun _ => H)
  have hweighted :
      (∑ z : Sum (Fin n) (Fin m), e z * wt z) =
        (∑ i : Fin n, e (Sum.inl i)) +
          H * (∑ j : Fin m, e (Sum.inr j)) := by
    simp only [wt, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      mul_one]
    have hysum :
        (∑ j : Fin m, e (Sum.inr j) * H) =
          H * (∑ j : Fin m, e (Sum.inr j)) := by
      calc
        (∑ j : Fin m, e (Sum.inr j) * H) =
            (∑ j : Fin m, e (Sum.inr j)) * H := by
              rw [← Finset.sum_mul]
        _ = H * (∑ j : Fin m, e (Sum.inr j)) := by rw [mul_comm]
    rw [hysum]
  have hfactor (z : Sum (Fin n) (Fin m)) :
      ((Sum.elim x y z) ^ e z).totalDegree ≤ e z * wt z := by
    cases z with
    | inl i =>
        simpa [wt] using
          (MvPolynomial.totalDegree_pow (x i) (e (Sum.inl i))).trans
            (Nat.mul_le_mul_left (e (Sum.inl i)) (hx i))
    | inr j =>
        simpa [wt] using
          (MvPolynomial.totalDegree_pow (y j) (e (Sum.inr j))).trans
            (Nat.mul_le_mul_left (e (Sum.inr j)) (hy j))
  have hprod :
      (∏ z : Sum (Fin n) (Fin m), (Sum.elim x y z) ^ e z).totalDegree ≤
        ∑ z : Sum (Fin n) (Fin m), e z * wt z := by
    calc
      _ ≤ ∑ z : Sum (Fin n) (Fin m),
          ((Sum.elim x y z) ^ e z).totalDegree :=
        MvPolynomial.totalDegree_finsetProd Finset.univ _
      _ ≤ _ := Finset.sum_le_sum fun z _ => hfactor z
  have hmon : (MvPolynomial.monomial e c : Poly (Sum (Fin n) (Fin m))) =
      MvPolynomial.C c * ∏ z : Sum (Fin n) (Fin m),
        (MvPolynomial.X z) ^ e z := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype] <;> simp
  have heval :
      MvPolynomial.aeval (Sum.elim x y) (MvPolynomial.monomial e c) =
        MvPolynomial.C c *
          ∏ z : Sum (Fin n) (Fin m), (Sum.elim x y z) ^ e z := by
    rw [hmon]
    simp
  calc
    _ = (MvPolynomial.C c *
        ∏ z : Sum (Fin n) (Fin m), (Sum.elim x y z) ^ e z).totalDegree := by
          rw [heval]
    _ ≤ (∏ z : Sum (Fin n) (Fin m), (Sum.elim x y z) ^ e z).totalDegree := by
          simpa using (MvPolynomial.totalDegree_mul
            (MvPolynomial.C c)
            (∏ z : Sum (Fin n) (Fin m), (Sum.elim x y z) ^ e z))
    _ ≤ _ := hprod.trans_eq hweighted

/-- Refined total-degree bound for substituting arbitrary low-degree source slots.
The `x` slots grow by at most one, while the `Y` contribution is charged only
for its source-slot exponent sum. -/
theorem aeval_totalDegree_refined_bound {n m : ℕ} {α : Type*}
    (p : Poly (Sum (Fin n) (Fin m)))
    (x : Fin n → Poly α) (y : Fin m → Poly α) (H : ℕ)
    (hH : 1 ≤ H)
    (hx : ∀ i, (x i).totalDegree ≤ 1)
    (hy : ∀ j, (y j).totalDegree ≤ H) :
    (MvPolynomial.aeval (Sum.elim x y) p).totalDegree ≤
      p.totalDegree + sourceYDegree p * (H - 1) := by
  classical
  have hrepr : p =
      ∑ e ∈ p.support, MvPolynomial.monomial e (MvPolynomial.coeff e p) :=
    p.as_sum
  have heval :
      MvPolynomial.aeval (Sum.elim x y) p =
        ∑ e ∈ p.support,
          MvPolynomial.aeval (Sum.elim x y)
            (MvPolynomial.monomial e (MvPolynomial.coeff e p)) := by
    calc
      MvPolynomial.aeval (Sum.elim x y) p =
          MvPolynomial.aeval (Sum.elim x y)
            (∑ e ∈ p.support, MvPolynomial.monomial e (MvPolynomial.coeff e p)) :=
        congrArg (MvPolynomial.aeval (Sum.elim x y)) hrepr
      _ = _ := by rw [map_sum]
  calc
    (MvPolynomial.aeval (Sum.elim x y) p).totalDegree =
        (∑ e ∈ p.support,
          MvPolynomial.aeval (Sum.elim x y)
            (MvPolynomial.monomial e (MvPolynomial.coeff e p))).totalDegree := by rw [heval]
    _ ≤ p.totalDegree + sourceYDegree p * (H - 1) := by
      apply MvPolynomial.totalDegree_finsetSum_le
      intro e he
      have hsource := MvPolynomial.le_totalDegree (p := p) he
      have hySlot : (∑ j : Fin m, e (Sum.inr j)) ≤ sourceYDegree p := by
        unfold sourceYDegree
        exact Finset.le_sup (f := fun e => ∑ j : Fin m, e (Sum.inr j)) he
      have hweight :
          (∑ i : Fin n, e (Sum.inl i)) +
              H * (∑ j : Fin m, e (Sum.inr j)) =
            e.sum (fun _ k => k) +
              (H - 1) * (∑ j : Fin m, e (Sum.inr j)) := by
        have hH' : H = (H - 1) + 1 := by omega
        calc
          (∑ i : Fin n, e (Sum.inl i)) +
              H * (∑ j : Fin m, e (Sum.inr j)) =
            (∑ i : Fin n, e (Sum.inl i)) +
              ((H - 1) + 1) * (∑ j : Fin m, e (Sum.inr j)) :=
                congrArg (fun h => (∑ i : Fin n, e (Sum.inl i)) +
                  h * (∑ j : Fin m, e (Sum.inr j))) hH'
          _ = (∑ i : Fin n, e (Sum.inl i)) +
                ((H - 1) * (∑ j : Fin m, e (Sum.inr j)) +
                  (∑ j : Fin m, e (Sum.inr j))) := by
                    rw [Nat.add_mul]
                    simp only [one_mul]
          _ = ((∑ i : Fin n, e (Sum.inl i)) +
                (∑ j : Fin m, e (Sum.inr j))) +
                (H - 1) * (∑ j : Fin m, e (Sum.inr j)) := by ac_rfl
          _ = e.sum (fun _ k => k) +
                (H - 1) * (∑ j : Fin m, e (Sum.inr j)) := by
                    rw [← sourceExponent_split]
      calc
        (MvPolynomial.aeval (Sum.elim x y)
            (MvPolynomial.monomial e (MvPolynomial.coeff e p))).totalDegree
            ≤ (∑ i : Fin n, e (Sum.inl i)) +
                H * (∑ j : Fin m, e (Sum.inr j)) :=
          aeval_monomial_degree_bound x y H hx hy e (MvPolynomial.coeff e p)
        _ = e.sum (fun _ k => k) +
              (H - 1) * (∑ j : Fin m, e (Sum.inr j)) := hweight
        _ ≤ p.totalDegree + (H - 1) * sourceYDegree p := by
          exact Nat.add_le_add hsource (Nat.mul_le_mul_left _ hySlot)
        _ = p.totalDegree + sourceYDegree p * (H - 1) := by rw [Nat.mul_comm]

/-- A signed-literal product in one coordinate, with arbitrary natural exponents. -/
def coordinateFactor (X : Poly (Fin 1)) (u v : ℕ) : Poly (Fin 1) :=
  X ^ u * (1 + X) ^ v

/-- Boolean multilinear reduction of a coordinate factor. -/
def coordinateReduction (X : Poly (Fin 1)) (u v : ℕ) : Poly (Fin 1) :=
  if u = 0 then (1 + X) ^ (if v = 0 then 0 else 1)
  else if v = 0 then X else 0

/-- A finite geometric quotient, recursively expressed without division. -/
def geometricQuotient (X : Poly (Fin 1)) : ℕ → Poly (Fin 1)
  | 0 => 0
  | 1 => 0
  | k + 2 => geometricQuotient X (k + 1) + X ^ k

/-- Boolean correction quotient for arbitrary coordinate exponents. -/
def coordinateQuotient (X : Poly (Fin 1)) (u v : ℕ) : Poly (Fin 1) :=
  if u = 0 then
    if v ≤ 1 then 0 else geometricQuotient (1 + X) v
  else if v = 0 then
    if u ≤ 1 then 0 else geometricQuotient X u
  else X ^ (u - 1) * (1 + X) ^ (v - 1)

/-- Geometric quotient identity for every positive exponent. -/
theorem geometric_quotient_identity (X : Poly (Fin 1)) (k : ℕ) :
    (X ^ 2 + X) * geometricQuotient X (k + 1) = X ^ (k + 1) + X := by
  induction k with
  | zero => simp [geometricQuotient, add_self_poly]
  | succ k ih =>
      rw [geometricQuotient, mul_add, ih]
      have hpower : (X ^ 2 + X) * X ^ k = X ^ (k + 2) + X ^ (k + 1) := by
        rw [add_mul]
        have hfirst : X ^ 2 * X ^ k = X ^ (k + 2) := by
          calc
            X ^ 2 * X ^ k = X ^ (2 + k) := (pow_add X 2 k).symm
            _ = X ^ (k + 2) := by congr 1; omega
        have hsecond : X * X ^ k = X ^ (k + 1) := by
          simpa using
            ((pow_add X 1 k).symm.trans (by congr 1; omega : X ^ (1 + k) = X ^ (k + 1)))
        rw [hfirst, hsecond]
      rw [hpower]
      calc
        X ^ (k + 1) + X + (X ^ (k + 2) + X ^ (k + 1)) =
            (X ^ (k + 1) + X ^ (k + 1)) + X ^ (k + 2) + X := by ac_rfl
        _ = X ^ (k + 2) + X := by rw [add_self_poly]; simp

/-- Exact univariate Boolean correction, including arbitrary literal multiplicities. -/
theorem coordinate_factor_correction (X : Poly (Fin 1)) (u v : ℕ) :
    coordinateFactor X u v + coordinateReduction X u v =
      (X ^ 2 + X) * coordinateQuotient X u v := by
  by_cases hu : u = 0
  · subst u
    by_cases hv0 : v = 0
    · subst v
      simpa [coordinateFactor, coordinateReduction, coordinateQuotient] using
        add_self_poly (1 : Poly (Fin 1))
    · by_cases hv1 : v = 1
      · subst v
        simpa [coordinateFactor, coordinateReduction, coordinateQuotient] using
          add_self_poly (1 + X)
      · have hvge : 2 ≤ v := by omega
        have hvEq : (v - 1) + 1 = v := by omega
        have hgeom := geometric_quotient_identity (1 + X) (v - 1)
        have hgen : ((1 + X) ^ 2 + (1 + X)) = X ^ 2 + X := by
          calc
            (1 + X) ^ 2 + (1 + X) = (1 + X ^ 2) + (1 + X) := by
              rw [add_sq_poly]
              simp
            _ = (1 + 1) + X ^ 2 + X := by ac_rfl
            _ = X ^ 2 + X := by
              rw [add_self_poly (1 : Poly (Fin 1))]
              simp
        rw [hvEq] at hgeom
        have htarget :
            (1 + X) ^ v + (1 + X) =
              (X ^ 2 + X) * geometricQuotient (1 + X) v := by
          rw [← hgen]
          exact hgeom.symm
        have hvn : ¬ v ≤ 1 := by omega
        simpa [coordinateFactor, coordinateReduction, coordinateQuotient,
          hv0, hvn] using htarget
  · by_cases hv : v = 0
    · subst v
      by_cases hu1 : u = 1
      · subst u
        simpa [coordinateFactor, coordinateReduction, coordinateQuotient] using
          add_self_poly X
      · have huge : 2 ≤ u := by omega
        have huEq : (u - 1) + 1 = u := by omega
        have hgeom := geometric_quotient_identity X (u - 1)
        rw [huEq] at hgeom
        have htarget : X ^ u + X = (X ^ 2 + X) * geometricQuotient X u :=
          hgeom.symm
        have hun : ¬ u ≤ 1 := by omega
        simpa [coordinateFactor, coordinateReduction, coordinateQuotient,
          hu, hun] using htarget
    · have huEq : (u - 1) + 1 = u := by omega
      have hvEq : (v - 1) + 1 = v := by omega
      simp only [coordinateFactor, coordinateReduction, coordinateQuotient,
        if_neg hu, if_neg hv]
      have hpowU : X ^ u = X ^ (u - 1) * X := by
        rw [← huEq, pow_add]
        simp
      have hpowV : (1 + X) ^ v = (1 + X) ^ (v - 1) * (1 + X) := by
        rw [← hvEq, pow_add]
        simp
      rw [hpowU, hpowV]
      have hgen : X ^ 2 + X = X * (1 + X) := by
        rw [mul_add, pow_two]
        simp only [mul_one]
        exact add_comm _ _
      rw [hgen]
      ring

/-- One coordinate's factor, Boolean reduction, and exact quotient. -/
structure FactorData (R : Type*) [Semiring R] where
  factor : R
  reduction : R
  quotient : R
  generator : R
  identity : factor + reduction = generator * quotient

/-- A verified coordinate factor packaged for the product telescope. -/
def coordinateFactorData (X : Poly (Fin 1)) (u v : ℕ) :
    FactorData (Poly (Fin 1)) where
  factor := coordinateFactor X u v
  reduction := coordinateReduction X u v
  quotient := coordinateQuotient X u v
  generator := X ^ 2 + X
  identity := coordinate_factor_correction X u v

/-- Product of original factors. -/
def factorProduct {R : Type*} [Semiring R] : List (FactorData R) → R
  | [] => 1
  | d :: ds => d.factor * factorProduct ds

/-- Product of Boolean-reduced factors. -/
def reductionProduct {R : Type*} [Semiring R] : List (FactorData R) → R
  | [] => 1
  | d :: ds => d.reduction * reductionProduct ds

/-- Recursive form of the telescoping correction. -/
def correction {R : Type*} [Semiring R] : List (FactorData R) → R
  | [] => 0
  | d :: ds =>
      (d.factor + d.reduction) * reductionProduct ds +
        d.factor * correction ds

/-- The factor-by-factor telescope holds in every commutative characteristic-two ring. -/
theorem telescoping_correction {R : Type*} [CommRing R] [CharP R 2]
    (xs : List (FactorData R)) :
    factorProduct xs + reductionProduct xs = correction xs := by
  induction xs with
  | nil =>
      change (1 : R) + 1 = 0
      calc
        (1 : R) + 1 = (2 : R) := by norm_num
        _ = 0 := CharP.cast_eq_zero R 2
  | cons d ds ih =>
      change d.factor * factorProduct ds + d.reduction * reductionProduct ds =
        (d.factor + d.reduction) * reductionProduct ds +
          d.factor * correction ds
      rw [← ih]
      have htwo : (1 : R) + 1 = 0 := by
        calc
          (1 : R) + 1 = (2 : R) := by norm_num
          _ = 0 := CharP.cast_eq_zero R 2
      have hcancel :
          d.factor * reductionProduct ds +
              d.factor * reductionProduct ds = 0 := by
        calc
          d.factor * reductionProduct ds +
              d.factor * reductionProduct ds =
            (1 + 1) * (d.factor * reductionProduct ds) := by ring
          _ = 0 := by rw [htwo]; simp
      calc
        d.factor * factorProduct ds + d.reduction * reductionProduct ds =
            (d.factor * factorProduct ds + d.reduction * reductionProduct ds) +
              (d.factor * reductionProduct ds +
                d.factor * reductionProduct ds) := by
                  rw [hcancel]
                  simp
        _ = (d.factor + d.reduction) * reductionProduct ds +
              d.factor * (factorProduct ds + reductionProduct ds) := by
                rw [add_mul, mul_add]
                ac_rfl

/-- Repair as a sequence of explicit generator-multiple terms. -/
def generatorCorrection {R : Type*} [Semiring R] : List (FactorData R) → R
  | [] => 0
  | d :: ds =>
      (d.generator * d.quotient) * reductionProduct ds +
        d.factor * generatorCorrection ds

/-- Each correction term uses its stated generator quotient. -/
theorem correction_is_generator_correction {R : Type*} [Semiring R]
    (xs : List (FactorData R)) :
    correction xs = generatorCorrection xs := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
      simp only [correction, generatorCorrection]
      rw [d.identity, ih]
/-- Product-level ordinary polynomial identity with every generator exposed. -/
theorem telescoping_generator_correction {R : Type*} [CommRing R] [CharP R 2]
    (xs : List (FactorData R)) :
    factorProduct xs + reductionProduct xs = generatorCorrection xs := by
  rw [telescoping_correction, correction_is_generator_correction]

end
end P06CNFPullback

namespace P06CNFPullback

noncomputable section

/-- Polynomial denoted by a variable-squarefree auxiliary sum. -/
def sqfAuxiliaryPolynomial {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s) (j : Fin m) : Poly (Fin n) :=
  auxiliaryPolynomial Q.toLegacy j

def sqfSpecializedLiteral {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (lit : Sum (Fin n) (Fin m) × Bool) : Poly (Fin n) :=
  specializedLiteral Q.toLegacy lit

/-- Apply a ring homomorphism to a verified local coordinate factor. -/
def mapFactorData {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (d : FactorData R) : FactorData S where
  factor := φ d.factor
  reduction := φ d.reduction
  quotient := φ d.quotient
  generator := φ d.generator
  identity := by
    simpa only [map_add, map_mul] using congrArg φ d.identity

theorem sourceZeroMap_sourceXEmbedding {n : ℕ} (p : Poly (Fin n)) :
    MvPolynomial.aeval BooleanLift.sourceZeroMap
      (MvPolynomial.aeval
        (fun i : Fin n => (MvPolynomial.X (Sum.inl i) : Poly (Sum (Fin n) (Fin n)))) p) =
        p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial e c =>
      calc
        MvPolynomial.aeval BooleanLift.sourceZeroMap
            (MvPolynomial.aeval
              (fun i : Fin n => (MvPolynomial.X (Sum.inl i) : Poly (Sum (Fin n) (Fin n))))
              (MvPolynomial.monomial e c)) =
          (MvPolynomial.C c : Poly (Fin n)) *
            ∏ i : Fin n, MvPolynomial.X i ^ e i := by
            simp [MvPolynomial.aeval_monomial, BooleanLift.sourceZeroMap]
        _ = MvPolynomial.monomial e c := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
          simp

private theorem aeval_X_rename_totalDegree_le {σ τ : Type*}
    (f : σ → τ) (p : Poly σ) :
    (MvPolynomial.aeval
      (fun i : σ => (MvPolynomial.X (f i) : Poly τ)) p).totalDegree ≤
      p.totalDegree := by
  calc
    (MvPolynomial.aeval
      (fun i : σ => (MvPolynomial.X (f i) : Poly τ)) p).totalDegree =
        (MvPolynomial.rename f p).totalDegree := by
      have h := MvPolynomial.aeval_rename (R := K) f
        (MvPolynomial.X : τ → Poly τ) p
      have heq :
          MvPolynomial.aeval (fun i : σ => (MvPolynomial.X (f i) : Poly τ)) p =
            MvPolynomial.rename f p := by
        calc
          _ = MvPolynomial.aeval (MvPolynomial.X : τ → Poly τ)
                (MvPolynomial.rename f p) := h.symm
          _ = MvPolynomial.rename f p := by simp [MvPolynomial.aeval_X_left]
      rw [heq]
    _ ≤ p.totalDegree := MvPolynomial.totalDegree_rename_le f p

theorem sourceBooleanMap_sourceXEmbedding {n : ℕ} (p : Poly (Fin n)) :
    MvPolynomial.aeval BooleanLift.sourceBooleanMap
      (MvPolynomial.aeval
        (fun i : Fin n => (MvPolynomial.X (Sum.inl i) : Poly (Sum (Fin n) (Fin n)))) p) =
        p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial e c =>
      calc
        MvPolynomial.aeval BooleanLift.sourceBooleanMap
            (MvPolynomial.aeval
              (fun i : Fin n => (MvPolynomial.X (Sum.inl i) : Poly (Sum (Fin n) (Fin n))))
              (MvPolynomial.monomial e c)) =
          (MvPolynomial.C c : Poly (Fin n)) *
            ∏ i : Fin n, MvPolynomial.X i ^ e i := by
            simp [MvPolynomial.aeval_monomial, BooleanLift.sourceBooleanMap,
              BooleanLift.booleanGenerator]
        _ = MvPolynomial.monomial e c := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
          simp

def coordinateFactorDataAt {n : ℕ} (i : Fin n) (u v : ℕ) :
    FactorData (Poly (Fin n)) :=
  mapFactorData (coordinateEmbedding i)
    (coordinateFactorData (MvPolynomial.X (0 : Fin 1)) u v)
def coordinatePolynomialAt {n : ℕ} (i : Fin n) (u v : ℕ) : Poly (Fin n) :=
  MvPolynomial.X i ^ u * (1 + MvPolynomial.X i) ^ v

/-- Product of the grouped positive/negative literal powers, one factor per
underlying variable. -/
def groupedLiteralProduct {n : ℕ} (term : List (Literal n)) : Poly (Fin n) :=
  ∏ i : Fin n, coordinatePolynomialAt i
    (positiveLiteralCount term i) (negativeLiteralCount term i)

private theorem finset_prod_update_point {n : ℕ}
    (f g : Fin n → Poly (Fin n)) (i : Fin n) (a : Poly (Fin n))
    (hpoint : f i = a * g i)
    (hoff : ∀ j, j ≠ i → f j = g j) :
    (∏ j : Fin n, f j) = a * (∏ j : Fin n, g j) := by
  classical
  have hsplit (h : Fin n → Poly (Fin n)) :
      (∏ j : Fin n, h j) = h i * (Finset.univ.erase i).prod h := by
    calc
      (∏ j : Fin n, h j) =
          (insert i (Finset.univ.erase i)).prod h := by
            rw [Finset.insert_erase (Finset.mem_univ i)]
      _ = h i * (Finset.univ.erase i).prod h := by
            rw [Finset.prod_insert (by simp)]
  have htail :
      (Finset.univ.erase i).prod f = (Finset.univ.erase i).prod g := by
    apply Finset.prod_congr rfl
    intro j hj
    exact hoff j (Finset.mem_erase.mp hj).1
  rw [hsplit f, hsplit g, hpoint, htail]
  ac_rfl

theorem literalProduct_eq_groupedLiteralProduct {n : ℕ}
    (term : List (Literal n)) :
    literalProduct (fun i => MvPolynomial.X i) term =
      groupedLiteralProduct term := by
  induction term with
  | nil => simp [literalProduct, groupedLiteralProduct, positiveLiteralCount,
      negativeLiteralCount, coordinatePolynomialAt]
  | cons lit rest ih =>
      let f : Fin n → Poly (Fin n) := fun i =>
        coordinatePolynomialAt i (positiveLiteralCount (lit :: rest) i)
          (negativeLiteralCount (lit :: rest) i)
      let g : Fin n → Poly (Fin n) := fun i =>
        coordinatePolynomialAt i (positiveLiteralCount rest i)
          (negativeLiteralCount rest i)
      have hpoint : f lit.1 = literalFactor (fun i => MvPolynomial.X i) lit * g lit.1 := by
        cases hs : lit.2 <;>
          simp [f, g, coordinatePolynomialAt, positiveLiteralCount,
            negativeLiteralCount, hs, literalFactor, pow_succ] <;> ring
      have hoff : ∀ i, i ≠ lit.1 → f i = g i := by
        intro i hi
        simp [f, g, coordinatePolynomialAt, positiveLiteralCount,
          negativeLiteralCount, hi, Ne.symm hi]
      calc
        literalProduct (fun i => MvPolynomial.X i) (lit :: rest) =
            literalFactor (fun i => MvPolynomial.X i) lit *
              literalProduct (fun i => MvPolynomial.X i) rest := by
                simp [literalProduct]
        _ = literalFactor (fun i => MvPolynomial.X i) lit *
              groupedLiteralProduct rest := by rw [ih]
        _ = groupedLiteralProduct (lit :: rest) := by
              have hgroup :
                  groupedLiteralProduct (lit :: rest) =
                    literalFactor (fun i => MvPolynomial.X i) lit *
                      groupedLiteralProduct rest := by
                unfold groupedLiteralProduct
                change (∏ i : Fin n, f i) =
                  literalFactor (fun i => MvPolynomial.X i) lit *
                    (∏ i : Fin n, g i)
                exact finset_prod_update_point f g lit.1
                  (literalFactor (fun i => MvPolynomial.X i) lit) hpoint hoff
              exact hgroup.symm

/-- A coordinate tag is retained alongside the local factor data so its
source-side Boolean slot is the matching `sourceZ i`. -/
structure TaggedCoordinateFactorData (n : ℕ) where
  coordinate : Fin n
  data : FactorData (Poly (Fin n))

def taggedFactorProduct {n : ℕ} (xs : List (TaggedCoordinateFactorData n)) :
    Poly (Fin n) :=
  factorProduct (xs.map TaggedCoordinateFactorData.data)

def taggedReductionProduct {n : ℕ} (xs : List (TaggedCoordinateFactorData n)) :
    Poly (Fin n) :=
  reductionProduct (xs.map TaggedCoordinateFactorData.data)

def taggedGeneratorCorrection {n : ℕ} (xs : List (TaggedCoordinateFactorData n)) :
    Poly (Fin n) :=
  generatorCorrection (xs.map TaggedCoordinateFactorData.data)

def taggedSourceRepair {n : ℕ} :
    List (TaggedCoordinateFactorData n) → Poly (Sum (Fin n) (Fin n))
  | [] => 0
  | d :: ds =>
      (MvPolynomial.X (Sum.inr d.coordinate) *
        MvPolynomial.aeval
          (fun i : Fin n => (MvPolynomial.X (Sum.inl i) : Poly (Sum (Fin n) (Fin n))))
          d.data.quotient) *
          MvPolynomial.aeval
            (fun i : Fin n => (MvPolynomial.X (Sum.inl i) : Poly (Sum (Fin n) (Fin n))))
            (taggedReductionProduct ds) +
        MvPolynomial.aeval
          (fun i : Fin n => (MvPolynomial.X (Sum.inl i) : Poly (Sum (Fin n) (Fin n))))
          d.data.factor * taggedSourceRepair ds

/-- Tagged coordinate factors satisfy the ordinary two-factor telescope. -/
theorem tagged_coordinate_telescope {n : ℕ}
    (xs : List (TaggedCoordinateFactorData n)) :
    taggedFactorProduct xs + taggedReductionProduct xs =
      taggedGeneratorCorrection xs :=
  telescoping_generator_correction (xs.map TaggedCoordinateFactorData.data)

theorem coordinateFactorDataAt_generator {n : ℕ} (i : Fin n) (u v : ℕ) :
    (coordinateFactorDataAt i u v).generator =
      (MvPolynomial.X i) ^ 2 + MvPolynomial.X i := by
  simp [coordinateFactorDataAt, mapFactorData, coordinateEmbedding,
    coordinateFactorData, map_add, map_pow]
theorem coordinateFactorDataAt_factor {n : ℕ} (i : Fin n) (u v : ℕ) :
    (coordinateFactorDataAt i u v).factor = coordinatePolynomialAt i u v := by
  simp [coordinateFactorDataAt, mapFactorData, coordinateEmbedding,
    coordinateFactorData, coordinateFactor, coordinatePolynomialAt]

def groupedTermFactorData {n : ℕ} (term : List (Literal n)) :
    List (TaggedCoordinateFactorData n) :=
  (Finset.univ.toList.map fun i =>
    { coordinate := i
      data := coordinateFactorDataAt i
        (positiveLiteralCount term i) (negativeLiteralCount term i) })

private theorem factorProduct_eq_list_prod {R : Type*} [Semiring R]
    (xs : List (FactorData R)) :
    factorProduct xs = (xs.map FactorData.factor).prod := by
  induction xs with
  | nil => rfl
  | cons d ds ih => simp [factorProduct, ih]

theorem groupedTermFactorData_product {n : ℕ} (term : List (Literal n)) :
    taggedFactorProduct (groupedTermFactorData term) = groupedLiteralProduct term := by
  classical
  unfold taggedFactorProduct
  rw [factorProduct_eq_list_prod]
  simp only [groupedTermFactorData, List.map_map, Function.comp_apply]
  change ((Finset.univ.toList.map fun i =>
      (coordinateFactorDataAt i (positiveLiteralCount term i)
        (negativeLiteralCount term i)).factor).prod) =
    ∏ i : Fin n, coordinatePolynomialAt i
      (positiveLiteralCount term i) (negativeLiteralCount term i)
  rw [← List.prod_toFinset
    (f := fun i => (coordinateFactorDataAt i
      (positiveLiteralCount term i) (negativeLiteralCount term i)).factor)
    (Finset.nodup_toList _)]
  simp [coordinateFactorDataAt_factor, coordinatePolynomialAt]

def coordinateReductionAt {n : ℕ} (i : Fin n) (u v : ℕ) : Poly (Fin n) :=
  coordinateEmbedding i (coordinateReduction (MvPolynomial.X (0 : Fin 1)) u v)

theorem coordinateFactorDataAt_reduction {n : ℕ} (i : Fin n) (u v : ℕ) :
    (coordinateFactorDataAt i u v).reduction = coordinateReductionAt i u v := by
  rfl

private theorem reductionProduct_eq_list_prod {R : Type*} [Semiring R]
    (xs : List (FactorData R)) :
    reductionProduct xs = (xs.map FactorData.reduction).prod := by
  induction xs with
  | nil => rfl
  | cons d ds ih => simp [reductionProduct, ih]

private theorem zmod_two_idempotent (b : K) : b ^ 2 + b = 0 := by
  have hval : b.val = 0 ∨ b.val = 1 := by
    have hb := ZMod.val_lt b
    omega
  have htwo : (2 : K) = 0 := by decide
  rcases hval with h | h
  · calc
      b ^ 2 + b = (0 : K) ^ 2 + 0 := by
        rw [← ZMod.natCast_zmod_val b, h]
        norm_num
      _ = 0 := by simp
  · calc
      b ^ 2 + b = (1 : K) ^ 2 + 1 := by
        rw [← ZMod.natCast_zmod_val b, h]
        norm_num
      _ = (2 : K) := by norm_num
      _ = 0 := htwo

private theorem zmod_add_eq_of_add_zero (x y : K) (hxy : x + y = 0) :
    x = y := by
  have htwo : (2 : K) = 0 := by decide
  have hxx : x + x = 0 := by
    calc
      x + x = (2 : K) * x := by ring
      _ = 0 := by rw [htwo]; simp
  calc
    x = x + 0 := by simp
    _ = x + (x + y) := by rw [hxy]
    _ = (x + x) + y := by ac_rfl
    _ = y := by rw [hxx]; simp

theorem coordinateReductionAt_eval_eq {n : ℕ}
    (a : Fin n → K) (i : Fin n) (u v : ℕ) :
    MvPolynomial.aeval a (coordinatePolynomialAt i u v) =
      MvPolynomial.aeval a (coordinateReductionAt i u v) := by
  have hid := congrArg (MvPolynomial.aeval a)
    (coordinateFactorDataAt i u v).identity
  simp only [map_add, map_mul] at hid
  rw [coordinateFactorDataAt_generator] at hid
  have hgen :
      MvPolynomial.aeval a
        ((MvPolynomial.X i : Poly (Fin n)) ^ 2 + MvPolynomial.X i) = 0 := by
    simp only [map_add, map_pow, MvPolynomial.aeval_X]
    exact zmod_two_idempotent (a i)
  rw [hgen, zero_mul] at hid
  apply zmod_add_eq_of_add_zero _ _ (by
    simpa only [coordinateFactorDataAt_factor,
      coordinateFactorDataAt_reduction] using hid)

private theorem one_add_X_degreeOf {n : ℕ} (i j : Fin n) :
    (1 + MvPolynomial.X i : Poly (Fin n)).degreeOf j ≤
      if j = i then 1 else 0 := by
  have hsum := MvPolynomial.degreeOf_add_le j
    (1 : Poly (Fin n)) (MvPolynomial.X i)
  by_cases hji : j = i
  · subst j
    simpa using hsum
  · simpa [MvPolynomial.degreeOf_X, hji] using hsum

private theorem geometricQuotient_totalDegree_le {X : Poly (Fin 1)}
    (hX : X.totalDegree ≤ 1) (k : ℕ) :
    (geometricQuotient X k).totalDegree ≤ k - 2 := by
  induction k with
  | zero => simp [geometricQuotient]
  | succ k ih =>
      cases k with
      | zero => simp [geometricQuotient]
      | succ k =>
          rw [geometricQuotient]
          have hrec :
              (geometricQuotient X (k + 1)).totalDegree ≤ k - 1 := by
            simpa using ih
          have hpow : (X ^ k).totalDegree ≤ k := by
            calc
              (X ^ k).totalDegree ≤ k * X.totalDegree :=
                MvPolynomial.totalDegree_pow X k
              _ ≤ k * 1 := Nat.mul_le_mul_left k hX
              _ = k := by simp
          calc
            (geometricQuotient X (k + 1) + X ^ k).totalDegree ≤
                max (geometricQuotient X (k + 1)).totalDegree
                  (X ^ k).totalDegree := MvPolynomial.totalDegree_add _ _
            _ ≤ k := max_le (by omega) hpow

private theorem coordinateQuotient_totalDegree_bound
    (X : Poly (Fin 1)) (hX : X.totalDegree ≤ 1) (u v : ℕ) :
    coordinateQuotient X u v = 0 ∨
      (coordinateQuotient X u v).totalDegree + 2 ≤ u + v := by
  by_cases hu : u = 0
  · subst u
    by_cases hv : v ≤ 1
    · left
      simp [coordinateQuotient, hv]
    · right
      have hvge : 2 ≤ v := by omega
      have hsum : (1 + X : Poly (Fin 1)).totalDegree ≤ 1 := by
        calc
          (1 + X).totalDegree ≤ max (1 : Poly (Fin 1)).totalDegree X.totalDegree :=
            MvPolynomial.totalDegree_add _ _
          _ ≤ 1 := by simpa using hX
      have hq := geometricQuotient_totalDegree_le hsum v
      simpa [coordinateQuotient, hv] using
        (show (geometricQuotient (1 + X) v).totalDegree + 2 ≤ v by omega)
  · by_cases hv : v = 0
    · subst v
      by_cases hu1 : u ≤ 1
      · left
        simp [coordinateQuotient, hu, hu1]
      · right
        have huge : 2 ≤ u := by omega
        have hq := geometricQuotient_totalDegree_le hX u
        simpa [coordinateQuotient, hu, hu1] using
          (show (geometricQuotient X u).totalDegree + 2 ≤ u by omega)
    · right
      have huPos : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr hu
      have hvPos : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr hv
      have hpowX : (X ^ (u - 1)).totalDegree ≤ u - 1 := by
        calc
          (X ^ (u - 1)).totalDegree ≤ (u - 1) * X.totalDegree :=
            MvPolynomial.totalDegree_pow X (u - 1)
          _ ≤ (u - 1) * 1 := Nat.mul_le_mul_left (u - 1) hX
          _ = u - 1 := by simp
      have hsum : (1 + X : Poly (Fin 1)).totalDegree ≤ 1 := by
        calc
          (1 + X).totalDegree ≤ max (1 : Poly (Fin 1)).totalDegree X.totalDegree :=
            MvPolynomial.totalDegree_add _ _
          _ ≤ 1 := by simpa using hX
      have hpowOne : ((1 + X) ^ (v - 1)).totalDegree ≤ v - 1 := by
        calc
          ((1 + X) ^ (v - 1)).totalDegree ≤
              (v - 1) * (1 + X).totalDegree :=
            MvPolynomial.totalDegree_pow _ _
          _ ≤ (v - 1) * 1 := Nat.mul_le_mul_left (v - 1) hsum
          _ = v - 1 := by simp
      have hmul := MvPolynomial.totalDegree_mul
        (X ^ (u - 1)) ((1 + X) ^ (v - 1))
      simpa [coordinateQuotient, hu, hv] using
        (show (X ^ (u - 1) * (1 + X) ^ (v - 1)).totalDegree + 2 ≤ u + v by
          omega)

theorem coordinateFactorDataAt_quotient {n : ℕ} (i : Fin n) (u v : ℕ) :
    (coordinateFactorDataAt i u v).quotient =
      coordinateEmbedding i (coordinateQuotient (MvPolynomial.X (0 : Fin 1)) u v) := by
  rfl

private theorem coordinateReductionAt_degreeOf {n : ℕ}
    (i j : Fin n) (u v : ℕ) :
    (coordinateReductionAt i u v).degreeOf j ≤ if j = i then 1 else 0 := by
  by_cases hu : u = 0 <;> by_cases hv : v = 0 <;>
    simp [coordinateReductionAt, coordinateEmbedding, coordinateReduction,
      hu, hv, one_add_X_degreeOf, MvPolynomial.degreeOf_X]

theorem groupedTermReductionProduct_eq_product {n : ℕ}
    (term : List (Literal n)) :
    taggedReductionProduct (groupedTermFactorData term) =
      ∏ i : Fin n, coordinateReductionAt i
        (positiveLiteralCount term i) (negativeLiteralCount term i) := by
  classical
  unfold taggedReductionProduct
  rw [reductionProduct_eq_list_prod]
  simp only [groupedTermFactorData, List.map_map]
  change ((Finset.univ.toList.map fun i =>
      coordinateReductionAt i
        (positiveLiteralCount term i) (negativeLiteralCount term i)).prod) =
    ∏ i : Fin n, coordinateReductionAt i
      (positiveLiteralCount term i) (negativeLiteralCount term i)
  rw [← List.prod_toFinset
    (f := fun i => coordinateReductionAt i
      (positiveLiteralCount term i) (negativeLiteralCount term i))
    (Finset.nodup_toList _)]
  simp

theorem groupedTermReductionProduct_degreeOf_le_one {n : ℕ}
    (term : List (Literal n)) (j : Fin n) :
    (taggedReductionProduct (groupedTermFactorData term)).degreeOf j ≤ 1 := by
  rw [groupedTermReductionProduct_eq_product]
  calc
    (∏ i : Fin n, coordinateReductionAt i
      (positiveLiteralCount term i) (negativeLiteralCount term i)).degreeOf j ≤
        ∑ i : Fin n, (coordinateReductionAt i
          (positiveLiteralCount term i) (negativeLiteralCount term i)).degreeOf j :=
      MvPolynomial.degreeOf_prod_le j Finset.univ
        (fun i : Fin n => coordinateReductionAt i
          (positiveLiteralCount term i) (negativeLiteralCount term i))
    _ ≤ ∑ i : Fin n, (if j = i then 1 else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      exact coordinateReductionAt_degreeOf i j
        (positiveLiteralCount term i) (negativeLiteralCount term i)
    _ = 1 := by simp

theorem groupedTermReductionProduct_eval_eq {n : ℕ}
    (a : Fin n → K) (term : List (Literal n)) :
    MvPolynomial.aeval a
        (taggedReductionProduct (groupedTermFactorData term)) =
      MvPolynomial.aeval a
        (literalProduct (fun i => MvPolynomial.X i) term) := by
  rw [groupedTermReductionProduct_eq_product]
  calc
    MvPolynomial.aeval a
        (∏ i : Fin n, coordinateReductionAt i
          (positiveLiteralCount term i) (negativeLiteralCount term i)) =
      ∏ i : Fin n, MvPolynomial.aeval a
        (coordinateReductionAt i
          (positiveLiteralCount term i) (negativeLiteralCount term i)) := by simp
    _ = ∏ i : Fin n, MvPolynomial.aeval a
        (coordinatePolynomialAt i
          (positiveLiteralCount term i) (negativeLiteralCount term i)) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact (coordinateReductionAt_eval_eq a i _ _).symm
    _ = MvPolynomial.aeval a (groupedLiteralProduct term) := by
      simp [groupedLiteralProduct]
    _ = MvPolynomial.aeval a
          (literalProduct (fun i => MvPolynomial.X i) term) := by
      rw [literalProduct_eq_groupedLiteralProduct]

theorem groupedTermFactorData_generator_bound {n : ℕ} (term : List (Literal n)) :
    ∀ d ∈ groupedTermFactorData term,
      d.data.generator = (MvPolynomial.X d.coordinate) ^ 2 +
        MvPolynomial.X d.coordinate := by
  intro d hd
  rcases List.mem_map.mp hd with ⟨i, hi, hdi⟩
  subst d
  exact coordinateFactorDataAt_generator i _ _

/-- The tagged repair vanishes when the new Boolean slots are set to zero. -/
theorem tagged_sourceRepair_maps_zero {n : ℕ}
    (xs : List (TaggedCoordinateFactorData n)) :
    MvPolynomial.aeval BooleanLift.sourceZeroMap (taggedSourceRepair xs) = 0 := by
  induction xs with
  | nil => simp [taggedSourceRepair]
  | cons d ds ih =>
      simp only [taggedSourceRepair, map_add, map_mul, map_pow]
      rw [sourceZeroMap_sourceXEmbedding, sourceZeroMap_sourceXEmbedding,
        ih, sourceZeroMap_sourceXEmbedding]
      simp [BooleanLift.sourceZeroMap]

/-- The Boolean substitution of the tagged repair is exactly the generator
correction polynomial from the telescope. -/
theorem tagged_sourceRepair_maps_boolean {n : ℕ}
    (xs : List (TaggedCoordinateFactorData n))
    (hgen : ∀ d ∈ xs,
      d.data.generator = (MvPolynomial.X d.coordinate) ^ 2 +
        MvPolynomial.X d.coordinate) :
    MvPolynomial.aeval BooleanLift.sourceBooleanMap (taggedSourceRepair xs) =
      generatorCorrection (xs.map TaggedCoordinateFactorData.data) := by
  change MvPolynomial.aeval BooleanLift.sourceBooleanMap
      (taggedSourceRepair xs) =
    generatorCorrection (xs.map TaggedCoordinateFactorData.data)
  induction xs with
  | nil => rfl
  | cons d ds ih =>
      have hd := hgen d (by simp)
      have ht : ∀ e ∈ ds,
          e.data.generator = (MvPolynomial.X e.coordinate) ^ 2 +
            MvPolynomial.X e.coordinate :=
        fun e he => hgen e (by simp [he])
      simp only [taggedSourceRepair, generatorCorrection, List.map_cons,
        taggedReductionProduct, reductionProduct, map_add, map_mul]
      rw [ih ht, hd]
      simp only [sourceBooleanMap_sourceXEmbedding]
      simp [BooleanLift.sourceBooleanMap, BooleanLift.booleanGenerator]

theorem groupedTermSourceRepair_maps_boolean {n : ℕ} (term : List (Literal n)) :
    MvPolynomial.aeval BooleanLift.sourceBooleanMap
      (taggedSourceRepair (groupedTermFactorData term)) =
      taggedGeneratorCorrection (groupedTermFactorData term) :=
  tagged_sourceRepair_maps_boolean (groupedTermFactorData term)
    (groupedTermFactorData_generator_bound term)

private theorem auxiliary_choices_bounded {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (clause : List (Sum (Fin n) (Fin m) × Bool)) :
    ∀ k ∈ auxiliaryExpansionChoices Q clause, k ≤ s + 1 := by
  induction clause with
  | nil => simp [auxiliaryExpansionChoices]
  | cons lit rest ih =>
      cases hlit : lit.1 with
      | inl i =>
          simpa [auxiliaryExpansionChoices, hlit] using ih
      | inr j =>
          simp only [auxiliaryExpansionChoices, hlit]
          intro k hk
          rcases List.mem_cons.mp hk with hk | hk
          · subst k
            have ht := Q.termBound j
            by_cases hs : lit.2 <;> simp [hs] <;> omega
          · exact ih k hk

private theorem sourceYDegree_le_totalDegree_ext {n m : ℕ}
    (p : Poly (Sum (Fin n) (Fin m))) :
    sourceYDegree p ≤ p.totalDegree := by
  unfold sourceYDegree
  apply Finset.sup_le
  intro e he
  have htotal := MvPolynomial.le_totalDegree (p := p) he
  have hsplit := sourceExponent_split e
  omega

/-- A degree-`D'` source IPS polynomial under a substitution whose ordinary
slots have degree at most one and auxiliary slots degree at most `H` has
degree at most `D' * H`. -/
theorem source_substitution_degree_product_bound {n m : ℕ} {α : Type*}
    (p : Poly (Sum (Fin n) (Fin m)))
    (x : Fin n → Poly α) (y : Fin m → Poly α)
    (D' H : ℕ) (hH : 1 ≤ H)
    (hp : p.totalDegree ≤ D')
    (hx : ∀ i, (x i).totalDegree ≤ 1)
    (hy : ∀ j, (y j).totalDegree ≤ H) :
    (MvPolynomial.aeval (Sum.elim x y) p).totalDegree ≤ D' * H := by
  have hsub := aeval_totalDegree_refined_bound p x y H hH hx hy
  have hY := sourceYDegree_le_totalDegree_ext p
  calc
    (MvPolynomial.aeval (Sum.elim x y) p).totalDegree
        ≤ p.totalDegree + sourceYDegree p * (H - 1) := hsub
    _ ≤ p.totalDegree + p.totalDegree * (H - 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right (H - 1) hY) _
    _ = p.totalDegree * H := by
      calc
        p.totalDegree + p.totalDegree * (H - 1) =
            p.totalDegree * 1 + p.totalDegree * (H - 1) := by simp
        _ = p.totalDegree * (1 + (H - 1)) := by rw [Nat.mul_add]
        _ = p.totalDegree * H := by congr 1; omega
    _ ≤ D' * H := Nat.mul_le_mul_right H hp

theorem one_le_cnfPullbackDegreeFactor (n w : ℕ) :
    1 ≤ cnfPullbackDegreeFactor n w :=
  Nat.le_max_left _ _

theorem cnfPullbackDegreeFactor_bounds (n w : ℕ) :
    (w + 1) * n ≤ cnfPullbackDegreeFactor n w ∧
      2 * n ≤ cnfPullbackDegreeFactor n w := by
  constructor
  · exact (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  · exact (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)

/-- Expand a product of finite sums by distributivity, retaining the recursive
sum-of-products structure used for certificate-size accounting. -/
def distributedProduct {α : Type*} [Semiring α] : List (List α) → α
  | [] => 1
  | choices :: rest =>
      (choices.map (fun term => term * distributedProduct rest)).sum

private theorem sourceBooleanAEval_list_sum {α : Type*} {n : ℕ}
    (f : α → Poly (Sum (Fin n) (Fin n)))
    (xs : List α) :
    MvPolynomial.aeval BooleanLift.sourceBooleanMap (xs.map f).sum =
      (xs.map fun x =>
        MvPolynomial.aeval BooleanLift.sourceBooleanMap (f x)).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp [ih]

private theorem list_sum_map_add {α R : Type*} [AddCommMonoid R]
    (xs : List α) (f g : α → R) :
    (xs.map fun x => f x + g x).sum =
      (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ac_rfl

private theorem list_sum_map_mul_right {α : Type*} [Semiring α]
    (terms : List α) (p : α) :
    (terms.map (fun term => term * p)).sum = terms.sum * p := by
  induction terms with
  | nil => simp
  | cons term rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, add_mul]
private theorem list_sum_map_mul_right_fun {α R : Type*} [Semiring R]
    (terms : List α) (f : α → R) (p : R) :
    (terms.map (fun term => f term * p)).sum =
      (terms.map f).sum * p := by
  induction terms with
  | nil => simp
  | cons term rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, add_mul]

private theorem list_sum_map_mul_left {α R : Type*} [Semiring R]
    (terms : List α) (f : α → R) (p : R) :
    (terms.map (fun term => p * f term)).sum =
      p * (terms.map f).sum := by
  induction terms with
  | nil => simp
  | cons term rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, mul_add]

private theorem sum_map_flatMap {α β γ : Type*} [AddCommMonoid γ]
    (xs : List α) (f : α → List β) (g : β → γ) :
    ((xs.flatMap f).map g).sum =
      (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append]
      rw [ih]
      rfl

private theorem literalProduct_append {n : ℕ}
    (left right : List (Literal n)) :
    literalProduct (fun i => MvPolynomial.X i) (left ++ right) =
      literalProduct (fun i => MvPolynomial.X i) left *
        literalProduct (fun i => MvPolynomial.X i) right := by
  simp [literalProduct, List.map_append, List.prod_append]

private theorem sum_map_product_append {n : ℕ}
    (terms : List (List (Literal n))) (left : List (Literal n)) :
    ((terms.map fun tail =>
      literalProduct (fun i => MvPolynomial.X i) (left ++ tail)).sum) =
      literalProduct (fun i => MvPolynomial.X i) left *
        (terms.map (literalProduct (fun i => MvPolynomial.X i))).sum := by
  simp only [literalProduct_append]
  exact list_sum_map_mul_left terms
    (literalProduct (fun i => MvPolynomial.X i)) _

theorem cartesianLiteralTerms_sum {n : ℕ}
    (choices : List (List (List (Literal n)))) :
    ((cartesianLiteralTerms choices).map
      (literalProduct (fun i => MvPolynomial.X i))).sum =
      distributedProduct
        (choices.map fun terms =>
          terms.map (literalProduct (fun i => MvPolynomial.X i))) := by
  induction choices with
  | nil => simp [cartesianLiteralTerms, distributedProduct, literalProduct]
  | cons terms rest ih =>
      simp only [cartesianLiteralTerms]
      rw [sum_map_flatMap]
      have hinner :
          ∀ term ∈ terms,
            ((cartesianLiteralTerms rest).map fun tail =>
              literalProduct (fun i => MvPolynomial.X i) (term ++ tail)).sum =
              literalProduct (fun i => MvPolynomial.X i) term *
                ((cartesianLiteralTerms rest).map
                  (literalProduct (fun i => MvPolynomial.X i))).sum := by
        intro term hterm
        exact sum_map_product_append _ term
      have hsum :
          (terms.map fun term =>
            ((cartesianLiteralTerms rest).map fun tail =>
              literalProduct (fun i => MvPolynomial.X i) (term ++ tail)).sum).sum =
            (terms.map (literalProduct (fun i => MvPolynomial.X i))).sum *
              ((cartesianLiteralTerms rest).map
                (literalProduct (fun i => MvPolynomial.X i))).sum := by
        calc
          _ = (terms.map fun term =>
                literalProduct (fun i => MvPolynomial.X i) term *
                  ((cartesianLiteralTerms rest).map
                    (literalProduct (fun i => MvPolynomial.X i))).sum).sum := by
                  apply congrArg List.sum
                  apply List.map_congr_left
                  intro term hterm
                  exact hinner term hterm
          _ = _ := list_sum_map_mul_right_fun terms
            (literalProduct (fun i => MvPolynomial.X i))
            ((cartesianLiteralTerms rest).map
              (literalProduct (fun i => MvPolynomial.X i))).sum
      simp only [List.map_map]
      calc
        _ = (terms.map fun term =>
              ((cartesianLiteralTerms rest).map fun tail =>
                literalProduct (fun i => MvPolynomial.X i) (term ++ tail)).sum).sum := by
                rfl
        _ = (terms.map (literalProduct (fun i => MvPolynomial.X i))).sum *
              ((cartesianLiteralTerms rest).map
                (literalProduct (fun i => MvPolynomial.X i))).sum := hsum
        _ = (terms.map (literalProduct (fun i => MvPolynomial.X i))).sum *
              distributedProduct
                (rest.map (fun ts =>
                  ts.map (literalProduct (fun i => MvPolynomial.X i)))) := by rw [ih]
        _ = distributedProduct
              ((terms.map (literalProduct (fun i => MvPolynomial.X i)) ::
                (rest.map (fun ts =>
                  ts.map (literalProduct (fun i => MvPolynomial.X i)))))) := by
                simp only [distributedProduct, List.map_cons]
                rw [list_sum_map_mul_right]

/-- The finite distributive expansion equals the product of the clause factors. -/
theorem distributedProduct_eq_list_product {α : Type*} [Semiring α]
    (choices : List (List α)) :
    distributedProduct choices = (choices.map List.sum).prod := by
  induction choices with
  | nil => rfl
  | cons terms rest ih =>
      simp only [distributedProduct, List.map_cons, List.prod_cons]
      rw [list_sum_map_mul_right, ih]

/-- The explicit term choices sum to each specialized literal factor. -/
def literalExpansionChoices {n m s : ℕ} (Q : AuxiliaryExpressionData n m s)
    (lit : Sum (Fin n) (Fin m) × Bool) : List (Poly (Fin n)) :=
  match lit.1 with
  | Sum.inl _ => [sqfSpecializedLiteral Q lit]
  | Sum.inr j =>
      let terms := (Q.terms j).map (literalProduct (fun i => MvPolynomial.X i))
      if lit.2 then (1 : Poly (Fin n)) :: terms else terms

theorem literal_expansion_choices_sum {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (lit : Sum (Fin n) (Fin m) × Bool) :
    (literalExpansionChoices Q lit).sum = sqfSpecializedLiteral Q lit := by
  cases hatom : lit.1 with
  | inl i =>
        simp [literalExpansionChoices, sqfSpecializedLiteral, specializedLiteral,
          AuxiliaryExpressionData.toLegacy, hatom]
  | inr j =>
      by_cases hneg : lit.2 <;>
        simp [literalExpansionChoices, sqfSpecializedLiteral, sqfAuxiliaryPolynomial,
          specializedLiteral, auxiliaryPolynomial, AuxiliaryExpressionData.toLegacy,
          xorProductSum, hatom, hneg]
@[simp] theorem literalExpansionLiteralTerms_products {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (lit : Sum (Fin n) (Fin m) × Bool) :
    (literalExpansionLiteralTerms Q lit).map
      (literalProduct (fun i => MvPolynomial.X i)) =
      literalExpansionChoices Q lit := by
  cases h : lit.1 with
  | inl i =>
      simp [literalExpansionLiteralTerms, literalExpansionChoices,
        sqfSpecializedLiteral, specializedLiteral, literalFactor, h, literalProduct]
  | inr j =>
      by_cases hneg : lit.2 <;>
        simp [literalExpansionLiteralTerms, literalExpansionChoices,
          sqfSpecializedLiteral, sqfAuxiliaryPolynomial, specializedLiteral,
          auxiliaryPolynomial, AuxiliaryExpressionData.toLegacy, xorProductSum,
          literalProduct, h, hneg]

theorem expanded_term_zero_repair {n m s : ℕ}
    (term : List (Literal n)) :
    MvPolynomial.aeval BooleanLift.sourceZeroMap
        (taggedSourceRepair (groupedTermFactorData term)) = 0 :=
  tagged_sourceRepair_maps_zero _

theorem expanded_term_factorization {n : ℕ} (term : List (Literal n)) :
    literalProduct (fun i => MvPolynomial.X i) term =
      taggedFactorProduct (groupedTermFactorData term) := by
  rw [literalProduct_eq_groupedLiteralProduct,
    groupedTermFactorData_product]

/-- Number of product summands generated by distributing all literal choices
of a clause; ordinary literals have a singleton choice list. -/
def clauseExpansionTermCount {n m s : ℕ} (Q : AuxiliaryExpressionData n m s)
    (clause : List (Sum (Fin n) (Fin m) × Bool)) : ℕ :=
  ((clause.map fun lit => (literalExpansionChoices Q lit).length).prod)

private theorem literal_choices_length {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (lit : Sum (Fin n) (Fin m) × Bool) :
    (literalExpansionChoices Q lit).length =
      match lit.1 with
      | Sum.inl _ => 1
      | Sum.inr j => (Q.terms j).length + (if lit.2 then 1 else 0) := by
  cases h : lit.1 with
  | inl i => simp [literalExpansionChoices, h]
  | inr j =>
      by_cases hneg : lit.2 <;>
        simp [literalExpansionChoices, h, hneg]

/-- Singleton ordinary-literal choices leave the count equal to the auxiliary
choice product. -/
theorem clause_expansion_term_count_eq_auxiliary {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (clause : List (Sum (Fin n) (Fin m) × Bool)) :
    clauseExpansionTermCount Q clause =
      expansionTermCount (auxiliaryExpansionChoices Q clause) := by
  induction clause with
  | nil => rfl
  | cons lit rest ih =>
      change (literalExpansionChoices Q lit).length *
        clauseExpansionTermCount Q rest =
        expansionTermCount (auxiliaryExpansionChoices Q (lit :: rest))
      cases h : lit.1 with
      | inl i =>
          have hlen : (literalExpansionChoices Q lit).length = 1 := by
            simp [literalExpansionChoices, h]
          rw [hlen]
          simp [auxiliaryExpansionChoices, h, expansionTermCount, ih]
      | inr j =>
          have hlen :
              (literalExpansionChoices Q lit).length =
                (Q.terms j).length + (if lit.2 then 1 else 0) := by
            simpa [h] using literal_choices_length Q lit
          rw [hlen]
          simp [auxiliaryExpansionChoices, h, expansionTermCount, ih]

/-- For a clause with at most `w` literal occurrences, explicit distribution
produces at most `(s+1)^w` product summands. -/
theorem clause_expansion_term_count_bound {n m s w : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (clause : List (Sum (Fin n) (Fin m) × Bool))
    (hwidth : auxiliaryWidth Q clause ≤ w) :
    clauseExpansionTermCount Q clause ≤ (s + 1) ^ w := by
  rw [clause_expansion_term_count_eq_auxiliary]
  exact expansion_term_count_bound s w (auxiliaryExpansionChoices Q clause)
    (auxiliary_choices_bounded Q clause) hwidth

/-- Every specialized clause polynomial is exactly the recursive sum-of-products
expansion of its explicit literal choices. -/
theorem specialized_clause_is_distributed_expansion {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (clause : List (Sum (Fin n) (Fin m) × Bool)) :
    sqfSpecializedClausePolynomial Q clause =
      distributedProduct (clause.map (literalExpansionChoices Q)) := by
  have hmap :
      clause.map (sqfSpecializedLiteral Q) =
        clause.map (fun lit => (literalExpansionChoices Q lit).sum) := by
    apply List.map_congr_left
    intro lit hlit
    exact (literal_expansion_choices_sum Q lit).symm
  calc
    sqfSpecializedClausePolynomial Q clause =
        (clause.map (fun lit => (literalExpansionChoices Q lit).sum)).prod := by
          change (clause.map (sqfSpecializedLiteral Q)).prod = _
          rw [hmap]
    _ = ((clause.map (literalExpansionChoices Q)).map List.sum).prod := by
          congr 1
          rw [List.map_map]
          rfl
    _ = distributedProduct (clause.map (literalExpansionChoices Q)) :=
      (distributedProduct_eq_list_product _).symm

theorem expanded_clause_terms_sum {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (clause : List (Sum (Fin n) (Fin m) × Bool)) :
    ((expandedClauseLiteralTerms Q clause).map
      (literalProduct (fun i => MvPolynomial.X i))).sum =
      sqfSpecializedClausePolynomial Q clause := by
  rw [expandedClauseLiteralTerms, cartesianLiteralTerms_sum]
  have hchoices :
      (clause.map (literalExpansionLiteralTerms Q)).map
          (fun terms => terms.map
            (literalProduct (fun i => MvPolynomial.X i))) =
        clause.map (literalExpansionChoices Q) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro lit hlit
    exact literalExpansionLiteralTerms_products Q lit
  rw [hchoices]
  exact (specialized_clause_is_distributed_expansion Q clause).symm

private theorem targetEval_list_sum {α : Type*} {n : ℕ}
    (a : Fin n → K) (f : α → Poly (Fin n)) (xs : List α) :
    MvPolynomial.eval a (xs.map f).sum =
      (xs.map fun x => MvPolynomial.eval a (f x)).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp [ih]

def expandedClauseSourceRepair {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (clause : List (Sum (Fin n) (Fin m) × Bool)) :
    Poly (Sum (Fin n) (Fin n)) :=
  ((expandedClauseLiteralTerms Q clause).map fun term =>
    taggedSourceRepair (groupedTermFactorData term)).sum

def expandedClauseLocalReplacement {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (clause : List (Sum (Fin n) (Fin m) × Bool)) : Poly (Fin n) :=
  ((expandedClauseLiteralTerms Q clause).map fun term =>
    taggedReductionProduct (groupedTermFactorData term)).sum
theorem expanded_clause_local_replacement_eval {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (clause : List (Sum (Fin n) (Fin m) × Bool))
    (a : Fin n → K) :
    MvPolynomial.aeval a (expandedClauseLocalReplacement Q clause) =
      MvPolynomial.aeval a (sqfSpecializedClausePolynomial Q clause) := by
  unfold expandedClauseLocalReplacement
  change MvPolynomial.eval a
      ((expandedClauseLiteralTerms Q clause).map fun term =>
        taggedReductionProduct (groupedTermFactorData term)).sum =
    MvPolynomial.eval a (sqfSpecializedClausePolynomial Q clause)
  rw [targetEval_list_sum]
  calc
    ((expandedClauseLiteralTerms Q clause).map fun term =>
        MvPolynomial.aeval a
          (taggedReductionProduct (groupedTermFactorData term))).sum =
      ((expandedClauseLiteralTerms Q clause).map fun term =>
        MvPolynomial.aeval a
          (literalProduct (fun i => MvPolynomial.X i) term)).sum := by
            apply congrArg List.sum
            apply List.map_congr_left
            intro term hterm
            exact groupedTermReductionProduct_eval_eq a term
    _ = MvPolynomial.aeval a
          ((expandedClauseLiteralTerms Q clause).map
            (literalProduct (fun i => MvPolynomial.X i))).sum :=
          (targetEval_list_sum a
            (literalProduct (fun i => MvPolynomial.X i))
            (expandedClauseLiteralTerms Q clause)).symm
    _ = MvPolynomial.aeval a (sqfSpecializedClausePolynomial Q clause) := by
          rw [expanded_clause_terms_sum]

private theorem list_sum_degreeOf_le_one {n : ℕ}
    (xs : List (Poly (Fin n))) (i : Fin n)
    (h : ∀ p ∈ xs, p.degreeOf i ≤ 1) :
    xs.sum.degreeOf i ≤ 1 := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
      have hp : p.degreeOf i ≤ 1 := h p (by simp)
      have htail : ∀ q ∈ ps, q.degreeOf i ≤ 1 := by
        intro q hq
        exact h q (by simp [hq])
      have hps := ih htail
      change (p + ps.sum).degreeOf i ≤ 1
      calc
        (p + ps.sum).degreeOf i ≤ max (p.degreeOf i) (ps.sum.degreeOf i) :=
          MvPolynomial.degreeOf_add_le i p ps.sum
        _ ≤ 1 := max_le hp hps

theorem expanded_clause_local_replacement_degreeOf_le_one {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (clause : List (Sum (Fin n) (Fin m) × Bool)) (i : Fin n) :
    (expandedClauseLocalReplacement Q clause).degreeOf i ≤ 1 := by
  unfold expandedClauseLocalReplacement
  apply list_sum_degreeOf_le_one
  intro p hp
  rcases List.mem_map.mp hp with ⟨term, hterm, hval⟩
  simpa [hval] using groupedTermReductionProduct_degreeOf_le_one term i

private theorem add_self_poly_ext {α : Type*} (p : Poly α) : p + p = 0 := by
  have htwo : (2 : K) = 0 := by decide
  calc
    p + p = (2 : Poly α) * p := by ring
    _ = 0 := by
      change MvPolynomial.C (2 : K) * p = 0
      rw [htwo]
      simp

private theorem sum_expanded_repairs_zero {n : ℕ}
    (terms : List (List (Literal n))) :
    MvPolynomial.aeval BooleanLift.sourceZeroMap
      ((terms.map fun term =>
        taggedSourceRepair (groupedTermFactorData term)).sum) = 0 := by
  induction terms with
  | nil => simp
  | cons term rest ih =>
      calc
        MvPolynomial.aeval BooleanLift.sourceZeroMap
            ((term :: rest).map fun item =>
              taggedSourceRepair (groupedTermFactorData item)).sum =
          MvPolynomial.aeval BooleanLift.sourceZeroMap
              (taggedSourceRepair (groupedTermFactorData term)) +
            MvPolynomial.aeval BooleanLift.sourceZeroMap
              ((rest.map fun item =>
                taggedSourceRepair (groupedTermFactorData item)).sum) := by simp
        _ = 0 := by
          have hterm := expanded_term_zero_repair (m := 0) (s := 0) term
          rw [hterm, ih]
          exact zero_add 0

theorem expanded_clause_source_repair_zero {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (clause : List (Sum (Fin n) (Fin m) × Bool)) :
    MvPolynomial.aeval BooleanLift.sourceZeroMap
      (expandedClauseSourceRepair Q clause) = 0 := by
  unfold expandedClauseSourceRepair
  exact sum_expanded_repairs_zero (expandedClauseLiteralTerms Q clause)

theorem expanded_clause_source_repair_boolean {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (clause : List (Sum (Fin n) (Fin m) × Bool)) :
    MvPolynomial.aeval BooleanLift.sourceBooleanMap
      (expandedClauseSourceRepair Q clause) =
      sqfSpecializedClausePolynomial Q clause +
        expandedClauseLocalReplacement Q clause := by
  unfold expandedClauseSourceRepair expandedClauseLocalReplacement
  rw [sourceBooleanAEval_list_sum
    (fun term => taggedSourceRepair (groupedTermFactorData term))
    (expandedClauseLiteralTerms Q clause)]
  calc
    ((expandedClauseLiteralTerms Q clause).map fun term =>
        MvPolynomial.aeval BooleanLift.sourceBooleanMap
          (taggedSourceRepair (groupedTermFactorData term))).sum =
      ((expandedClauseLiteralTerms Q clause).map fun term =>
        literalProduct (fun i => MvPolynomial.X i) term +
          taggedReductionProduct (groupedTermFactorData term)).sum := by
            apply congrArg List.sum
            apply List.map_congr_left
            intro term hterm
            calc
              MvPolynomial.aeval BooleanLift.sourceBooleanMap
                  (taggedSourceRepair (groupedTermFactorData term)) =
                taggedGeneratorCorrection (groupedTermFactorData term) :=
                  groupedTermSourceRepair_maps_boolean term
              _ = taggedFactorProduct (groupedTermFactorData term) +
                  taggedReductionProduct (groupedTermFactorData term) :=
                    (tagged_coordinate_telescope _).symm
              _ = literalProduct (fun i => MvPolynomial.X i) term +
                  taggedReductionProduct (groupedTermFactorData term) := by
                    rw [expanded_term_factorization]
    _ = ((expandedClauseLiteralTerms Q clause).map
          (literalProduct (fun i => MvPolynomial.X i))).sum +
        ((expandedClauseLiteralTerms Q clause).map fun term =>
          taggedReductionProduct (groupedTermFactorData term)).sum := by
          rw [list_sum_map_add]
    _ = sqfSpecializedClausePolynomial Q clause +
        ((expandedClauseLiteralTerms Q clause).map fun term =>
          taggedReductionProduct (groupedTermFactorData term)).sum := by
          rw [expanded_clause_terms_sum]

theorem definition_clause_local_replacement_zero {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (clause : List (Sum (Fin n) (Fin m) × Bool))
    (hdef : ∀ a : Fin n → K,
      MvPolynomial.aeval a (sqfSpecializedClausePolynomial Q clause) = 0) :
    expandedClauseLocalReplacement Q clause = 0 := by
  apply multilinear_zero_of_boolean_eval
  · intro i
    exact expanded_clause_local_replacement_degreeOf_le_one Q clause i
  · intro a
    have heval := expanded_clause_local_replacement_eval Q clause a
    have hlocal : MvPolynomial.eval a
        (expandedClauseLocalReplacement Q clause) =
        MvPolynomial.eval a (sqfSpecializedClausePolynomial Q clause) := by
      simpa using heval
    rw [hlocal]
    exact hdef a

private theorem literalFactor_degreeOf_bound {n : ℕ}
    (i : Fin n) (lit : Literal n) :
    (literalFactor (fun j : Fin n => MvPolynomial.X j) lit).degreeOf i ≤
      if i = lit.1 then 1 else 0 := by
  by_cases hi : i = lit.1
  · subst i
    by_cases hs : lit.2 = true
    · simpa [literalFactor, hs] using one_add_X_degreeOf lit.1 lit.1
    · simp [literalFactor, hs, MvPolynomial.degreeOf_X]
  · by_cases hs : lit.2 = true
    · simp [literalFactor, hs, Ne.symm hi, one_add_X_degreeOf]
    · simp [literalFactor, hs, hi, MvPolynomial.degreeOf_X_of_ne]

private theorem originalClause_degreeOf_bound_of_nodup {n : ℕ}
    (clause : List (Literal n))
    (hnodup : (clause.map fun lit => lit.1).Nodup) (i : Fin n) :
    (originalClausePolynomial clause).degreeOf i ≤
      if i ∈ clause.map (fun lit => lit.1) then 1 else 0 := by
  induction clause with
  | nil => simp [originalClausePolynomial]
  | cons lit rest ih =>
      have hnod := List.nodup_cons.mp hnodup
      have htail := ih hnod.2
      have hfactor := literalFactor_degreeOf_bound i lit
      have hmul := MvPolynomial.degreeOf_mul_le i
        (literalFactor (fun j : Fin n => MvPolynomial.X j) lit)
        (originalClausePolynomial rest)
      change (literalFactor (fun j : Fin n => MvPolynomial.X j) lit *
        originalClausePolynomial rest).degreeOf i ≤
          if i ∈ lit.1 :: rest.map (fun item => item.1) then 1 else 0
      by_cases hi : i = lit.1
      · have hnot : i ∉ rest.map (fun item => item.1) := by
          subst i
          exact hnod.1
        have hrest : (originalClausePolynomial rest).degreeOf i ≤ 0 := by
          simpa [hnot] using htail
        have hmem : i ∈ lit.1 :: rest.map (fun item => item.1) := by
          simp [hi]
        rw [if_pos hmem]

        calc
          _ ≤ (literalFactor (fun j : Fin n => MvPolynomial.X j) lit).degreeOf i +
                (originalClausePolynomial rest).degreeOf i := hmul
          _ ≤ 1 := by
            have hf : (literalFactor (fun j : Fin n => MvPolynomial.X j) lit).degreeOf i ≤ 1 := by
              simpa [hi] using hfactor
            omega
      · have hfactor0 :
            (literalFactor (fun j : Fin n => MvPolynomial.X j) lit).degreeOf i ≤ 0 := by
          simpa [hi] using hfactor
        change (literalFactor (fun j : Fin n => MvPolynomial.X j) lit *
          originalClausePolynomial rest).degreeOf i ≤
            if i ∈ lit.1 :: rest.map (fun item => item.1) then 1 else 0
        calc
          _ ≤ (literalFactor (fun j : Fin n => MvPolynomial.X j) lit).degreeOf i +
                (originalClausePolynomial rest).degreeOf i := hmul
          _ ≤ 0 + (if i ∈ rest.map (fun item => item.1) then 1 else 0) :=
            add_le_add hfactor0 htail
          _ = if i ∈ lit.1 :: rest.map (fun item => item.1) then 1 else 0 := by
            simp [hi, List.mem_cons]

private theorem originalClause_degreeOf_le_one_of_nodup {n : ℕ}
    (clause : List (Literal n))
    (hnodup : (clause.map fun lit => lit.1).Nodup) (i : Fin n) :
    (originalClausePolynomial clause).degreeOf i ≤ 1 := by
  have h := originalClause_degreeOf_bound_of_nodup clause hnodup i
  exact h.trans (by split_ifs <;> omega)

theorem replacement_clause_local_replacement_eq_original {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (clause : List (Sum (Fin n) (Fin m) × Bool))
    (original : List (Literal n))
    (horiginal : (original.map fun lit => lit.1).Nodup)
    (heq : ∀ a : Fin n → K,
      MvPolynomial.aeval a
        (sqfSpecializedClausePolynomial Q clause +
          originalClausePolynomial original) = 0) :
    expandedClauseLocalReplacement Q clause =
      originalClausePolynomial original := by
  have hsum :
      expandedClauseLocalReplacement Q clause +
        originalClausePolynomial original = 0 := by
    apply multilinear_zero_of_boolean_eval
    · intro i
      calc
        (expandedClauseLocalReplacement Q clause +
          originalClausePolynomial original).degreeOf i ≤
            max ((expandedClauseLocalReplacement Q clause).degreeOf i)
              ((originalClausePolynomial original).degreeOf i) :=
          MvPolynomial.degreeOf_add_le i _ _
        _ ≤ 1 :=
          max_le (expanded_clause_local_replacement_degreeOf_le_one Q clause i)
            (originalClause_degreeOf_le_one_of_nodup original horiginal i)
    · intro a
      have heval := expanded_clause_local_replacement_eval Q clause a
      have hlocal : MvPolynomial.eval a
          (expandedClauseLocalReplacement Q clause) =
          MvPolynomial.eval a (sqfSpecializedClausePolynomial Q clause) := by
        simpa using heval
      rw [map_add, hlocal]
      simpa using heq a
  calc
    expandedClauseLocalReplacement Q clause =
        expandedClauseLocalReplacement Q clause + 0 := by simp
    _ = expandedClauseLocalReplacement Q clause +
        (expandedClauseLocalReplacement Q clause +
          originalClausePolynomial original) := by rw [hsum]
    _ = (expandedClauseLocalReplacement Q clause +
          expandedClauseLocalReplacement Q clause) +
          originalClausePolynomial original := by ac_rfl
    _ = originalClausePolynomial original := by
      rw [add_self_poly_ext]
      simp

theorem definition_clause_source_slot_identity {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (clause : List (Sum (Fin n) (Fin m) × Bool))
    (hdef : ∀ a : Fin n → K,
      MvPolynomial.aeval a (sqfSpecializedClausePolynomial Q clause) = 0) :
    MvPolynomial.aeval BooleanLift.sourceBooleanMap
      (expandedClauseSourceRepair Q clause) =
      sqfSpecializedClausePolynomial Q clause := by
  rw [expanded_clause_source_repair_boolean,
    definition_clause_local_replacement_zero Q clause hdef]
  simp

def groupedCoordinateDegree {n : ℕ} (term : List (Literal n)) (i : Fin n) : ℕ :=
  positiveLiteralCount term i + negativeLiteralCount term i

private theorem signedLiteralCount_eq_variableCount {n : ℕ}
    (term : List (Literal n)) (i : Fin n) :
    positiveLiteralCount term i + negativeLiteralCount term i =
      (term.filter fun lit => lit.1 = i).length := by
  induction term with
  | nil => simp [positiveLiteralCount, negativeLiteralCount]
  | cons lit rest ih =>
      by_cases hvar : lit.1 = i <;> by_cases hsign : lit.2
      · simp [positiveLiteralCount, negativeLiteralCount, hvar, hsign] at ih ⊢ <;> omega
      · simp [positiveLiteralCount, negativeLiteralCount, hvar, hsign] at ih ⊢ <;> omega
      · simp [positiveLiteralCount, negativeLiteralCount, hvar, hsign] at ih ⊢ <;> omega
      · simp [positiveLiteralCount, negativeLiteralCount, hvar, hsign] at ih ⊢ <;> omega

theorem groupedCoordinateDegree_sum_eq_length {n : ℕ}
    (term : List (Literal n)) :
    (∑ i : Fin n, groupedCoordinateDegree term i) = term.length := by
  induction term with
  | nil => simp [groupedCoordinateDegree, positiveLiteralCount, negativeLiteralCount]
  | cons lit rest ih =>
      have hcoord (i : Fin n) :
          groupedCoordinateDegree (lit :: rest) i =
            (if lit.1 = i then 1 else 0) + groupedCoordinateDegree rest i := by
        calc
          groupedCoordinateDegree (lit :: rest) i =
              ((lit :: rest).filter fun x => x.1 = i).length :=
            signedLiteralCount_eq_variableCount _ _
          _ = (if lit.1 = i then 1 else 0) +
              (rest.filter fun x => x.1 = i).length := by
                by_cases hvar : lit.1 = i <;> simp [List.filter_cons, hvar] <;> omega
          _ = (if lit.1 = i then 1 else 0) + groupedCoordinateDegree rest i := by
                rw [← signedLiteralCount_eq_variableCount]
                simp [groupedCoordinateDegree]
      calc
        _ = ∑ i : Fin n,
              ((if lit.1 = i then 1 else 0) + groupedCoordinateDegree rest i) :=
          Finset.sum_congr rfl (fun i _ => hcoord i)
        _ = (∑ i : Fin n, if lit.1 = i then 1 else 0) +
            ∑ i : Fin n, groupedCoordinateDegree rest i := Finset.sum_add_distrib
        _ = (lit :: rest).length := by simp [ih] <;> omega

private theorem coordinateEmbedding_totalDegree_le {n : ℕ}
    (i : Fin n) (p : Poly (Fin 1)) :
    (coordinateEmbedding i p).totalDegree ≤ p.totalDegree :=
  aeval_X_rename_totalDegree_le (fun _ : Fin 1 => i) p

private theorem coordinatePolynomialAt_totalDegree_le {n : ℕ}
    (i : Fin n) (u v : ℕ) :
    (coordinatePolynomialAt i u v).totalDegree ≤ u + v := by
  have hX : (MvPolynomial.X i : Poly (Fin n)).totalDegree ≤ 1 := by simp
  have hOneX : (1 + MvPolynomial.X i : Poly (Fin n)).totalDegree ≤ 1 := by
    calc
      _ ≤ max (1 : Poly (Fin n)).totalDegree
          (MvPolynomial.X i).totalDegree := MvPolynomial.totalDegree_add _ _
      _ ≤ 1 := max_le (by simp) hX
  have hu : ((MvPolynomial.X i : Poly (Fin n)) ^ u).totalDegree ≤ u := by
    calc
      _ ≤ u * (MvPolynomial.X i : Poly (Fin n)).totalDegree :=
        MvPolynomial.totalDegree_pow _ _
      _ ≤ u * 1 := Nat.mul_le_mul_left u hX
      _ = u := by simp
  have hv : ((1 + MvPolynomial.X i : Poly (Fin n)) ^ v).totalDegree ≤ v := by
    calc
      _ ≤ v * (1 + MvPolynomial.X i : Poly (Fin n)).totalDegree :=
        MvPolynomial.totalDegree_pow _ _
      _ ≤ v * 1 := Nat.mul_le_mul_left v hOneX
      _ = v := by simp
  calc
    _ ≤ ((MvPolynomial.X i : Poly (Fin n)) ^ u).totalDegree +
        ((1 + MvPolynomial.X i : Poly (Fin n)) ^ v).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ u + v := Nat.add_le_add hu hv

private theorem coordinateReductionAt_totalDegree_le_count {n : ℕ}
    (i : Fin n) (u v : ℕ) :
    (coordinateReductionAt i u v).totalDegree ≤ u + v := by
  have hX : (MvPolynomial.X (0 : Fin 1) : Poly (Fin 1)).totalDegree ≤ 1 := by simp
  have hOneX : (1 + MvPolynomial.X (0 : Fin 1) : Poly (Fin 1)).totalDegree ≤ 1 := by
    calc
      _ ≤ max (1 : Poly (Fin 1)).totalDegree
          (MvPolynomial.X (0 : Fin 1)).totalDegree := MvPolynomial.totalDegree_add _ _
      _ ≤ 1 := max_le (by simp) hX
  have hbase : (coordinateReduction (MvPolynomial.X (0 : Fin 1)) u v).totalDegree ≤ 1 := by
    by_cases hu : u = 0
    · by_cases hv : v = 0
      · simp [coordinateReduction, hu, hv]
      · simpa [coordinateReduction, hu, hv] using hOneX
    · by_cases hv : v = 0 <;>
        simp [coordinateReduction, hu, hv]
  have hemb := coordinateEmbedding_totalDegree_le i
    (coordinateReduction (MvPolynomial.X (0 : Fin 1)) u v)
  by_cases hzero : u + v = 0
  · have hu : u = 0 := by omega
    have hv : v = 0 := by omega
    simp [coordinateReductionAt, coordinateEmbedding, coordinateReduction, hu, hv]
  · have hpos : 1 ≤ u + v := by omega
    exact hemb.trans (hbase.trans hpos)

private theorem grouped_coordinate_data_degree_properties {n : ℕ}
    (term : List (Literal n)) (d : TaggedCoordinateFactorData n)
    (hd : d ∈ groupedTermFactorData term) :
    d.data.factor.totalDegree ≤ groupedCoordinateDegree term d.coordinate ∧
    d.data.reduction.totalDegree ≤ groupedCoordinateDegree term d.coordinate ∧
    (d.data.quotient = 0 ∨
      d.data.quotient.totalDegree + 2 ≤ groupedCoordinateDegree term d.coordinate) ∧
    (groupedCoordinateDegree term d.coordinate = 0 →
      d.data.factor = 1 ∧ d.data.quotient = 0) := by
  classical
  rcases List.mem_map.mp hd with ⟨i, hi, rfl⟩
  constructor
  · rw [coordinateFactorDataAt_factor]
    exact coordinatePolynomialAt_totalDegree_le i
      (positiveLiteralCount term i) (negativeLiteralCount term i)
  constructor
  · simpa [groupedCoordinateDegree, coordinateFactorDataAt_reduction] using
      coordinateReductionAt_totalDegree_le_count i
        (positiveLiteralCount term i) (negativeLiteralCount term i)
  constructor
  · rcases coordinateQuotient_totalDegree_bound
        (MvPolynomial.X (0 : Fin 1)) (by simp)
        (positiveLiteralCount term i) (negativeLiteralCount term i) with hq | hq
    · left
      rw [coordinateFactorDataAt_quotient, hq]
      simp
    · right
      have hemb := coordinateEmbedding_totalDegree_le i
        (coordinateQuotient (MvPolynomial.X (0 : Fin 1))
          (positiveLiteralCount term i) (negativeLiteralCount term i))
      have hbound := Nat.add_le_add_right hemb 2 |>.trans hq
      simpa [coordinateFactorDataAt_quotient, groupedCoordinateDegree] using hbound
  · intro hdegree
    have hu : positiveLiteralCount term i = 0 := by
      dsimp [groupedCoordinateDegree] at hdegree
      omega
    have hv : negativeLiteralCount term i = 0 := by
      dsimp [groupedCoordinateDegree] at hdegree
      omega
    constructor
    · rw [coordinateFactorDataAt_factor]
      simp [coordinatePolynomialAt, hu, hv]
    · rw [coordinateFactorDataAt_quotient]
      simp [coordinateQuotient, hu, hv]

private def sourceSlotEmbed {n : ℕ} (p : Poly (Fin n)) :
    Poly (Sum (Fin n) (Fin n)) :=
  MvPolynomial.aeval
    (fun i : Fin n => (MvPolynomial.X (Sum.inl i) : Poly (Sum (Fin n) (Fin n)))) p

private theorem sourceSlotEmbed_totalDegree_le {n : ℕ} (p : Poly (Fin n)) :
    (sourceSlotEmbed p).totalDegree ≤ p.totalDegree :=
  aeval_X_rename_totalDegree_le (fun i : Fin n => Sum.inl i) p

private theorem taggedReductionProduct_totalDegree_bound {n : ℕ}
    (xs : List (TaggedCoordinateFactorData n))
    (degree : TaggedCoordinateFactorData n → ℕ)
    (hred : ∀ d ∈ xs, d.data.reduction.totalDegree ≤ degree d) :
    (taggedReductionProduct xs).totalDegree ≤ (xs.map degree).sum := by
  induction xs with
  | nil => simp [taggedReductionProduct, reductionProduct]
  | cons d ds ih =>
      have htail : ∀ e ∈ ds, e.data.reduction.totalDegree ≤ degree e := by
        intro e he
        exact hred e (by simp [he])
      have ih' := ih htail
      have hd := hred d (by simp)
      simp only [taggedReductionProduct, List.map_cons, reductionProduct]
      calc
        (d.data.reduction * taggedReductionProduct ds).totalDegree ≤
            d.data.reduction.totalDegree +
              (taggedReductionProduct ds).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
        _ ≤ degree d + (ds.map degree).sum :=
          Nat.add_le_add hd ih'

private theorem taggedSourceRepair_degree_and_zero {n : ℕ}
    (xs : List (TaggedCoordinateFactorData n))
    (degree : TaggedCoordinateFactorData n → ℕ)
    (hfactor : ∀ d ∈ xs, d.data.factor.totalDegree ≤ degree d)
    (hred : ∀ d ∈ xs, d.data.reduction.totalDegree ≤ degree d)
    (hquot : ∀ d ∈ xs,
      d.data.quotient = 0 ∨ d.data.quotient.totalDegree + 2 ≤ degree d)
    (hzero : ∀ d ∈ xs, degree d = 0 →
      d.data.factor = 1 ∧ d.data.quotient = 0) :
    (taggedSourceRepair xs).totalDegree ≤ (xs.map degree).sum - 1 ∧
      ((xs.map degree).sum = 0 → taggedSourceRepair xs = 0) := by
  induction xs with
  | nil =>
      constructor
      · simp [taggedSourceRepair]
      · intro _
        simp [taggedSourceRepair]
  | cons d ds ih =>
      have hfactorTail : ∀ e ∈ ds, e.data.factor.totalDegree ≤ degree e := by
        intro e he
        exact hfactor e (by simp [he])
      have hredTail : ∀ e ∈ ds, e.data.reduction.totalDegree ≤ degree e := by
        intro e he
        exact hred e (by simp [he])
      have hquotTail : ∀ e ∈ ds,
          e.data.quotient = 0 ∨ e.data.quotient.totalDegree + 2 ≤ degree e := by
        intro e he
        exact hquot e (by simp [he])
      have hzeroTail : ∀ e ∈ ds, degree e = 0 →
          e.data.factor = 1 ∧ e.data.quotient = 0 := by
        intro e he hz
        exact hzero e (by simp [he]) hz
      have ih' := ih hfactorTail hredTail hquotTail hzeroTail
      have hfactorD := hfactor d (by simp)
      have hquotD := hquot d (by simp)
      have hzeroD := hzero d (by simp)
      let tailBudget := (ds.map degree).sum
      have hbudget : ((d :: ds).map degree).sum = degree d + tailBudget := by
        simp [tailBudget]
      have hredProd := taggedReductionProduct_totalDegree_bound ds degree hredTail
      constructor
      · by_cases hd0 : degree d = 0
        · rcases hzeroD hd0 with ⟨hfactorOne, hquotZero⟩
          have htailDeg := ih'.1
          simpa [taggedSourceRepair, hfactorOne, hquotZero, hbudget,
            tailBudget, hd0] using htailDeg
        · have hdpos : 1 ≤ degree d := by omega
          have hfirst :
              ((MvPolynomial.X (Sum.inr d.coordinate) *
                  sourceSlotEmbed d.data.quotient) *
                sourceSlotEmbed (taggedReductionProduct ds)).totalDegree ≤
                degree d + tailBudget - 1 := by
            rcases hquotD with hqzero | hqbound
            · have hnonneg : 0 ≤ degree d + tailBudget - 1 := Nat.zero_le _
              simpa [sourceSlotEmbed, hqzero] using hnonneg
            · have hqEmbed :=
                sourceSlotEmbed_totalDegree_le d.data.quotient
              have hredEmbed :=
                (sourceSlotEmbed_totalDegree_le (taggedReductionProduct ds)).trans hredProd
              have hZ :
                  (MvPolynomial.X (Sum.inr d.coordinate) :
                    Poly (Sum (Fin n) (Fin n))).totalDegree = 1 := by simp
              calc
                _ ≤ (MvPolynomial.X (Sum.inr d.coordinate) :
                    Poly (Sum (Fin n) (Fin n))).totalDegree +
                      (sourceSlotEmbed d.data.quotient).totalDegree +
                      (sourceSlotEmbed (taggedReductionProduct ds)).totalDegree := by
                    calc
                      _ ≤ ((MvPolynomial.X (Sum.inr d.coordinate) :
                            Poly (Sum (Fin n) (Fin n))) *
                            sourceSlotEmbed d.data.quotient).totalDegree +
                          (sourceSlotEmbed (taggedReductionProduct ds)).totalDegree :=
                        MvPolynomial.totalDegree_mul _ _
                      _ ≤ ((MvPolynomial.X (Sum.inr d.coordinate) :
                            Poly (Sum (Fin n) (Fin n))).totalDegree +
                            (sourceSlotEmbed d.data.quotient).totalDegree) +
                          (sourceSlotEmbed (taggedReductionProduct ds)).totalDegree :=
                        Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
                _ ≤ 1 + d.data.quotient.totalDegree + tailBudget :=
                  Nat.add_le_add (Nat.add_le_add (le_of_eq hZ) hqEmbed) hredEmbed
                _ ≤ degree d + tailBudget - 1 := by omega
          have hsecond :
              (sourceSlotEmbed d.data.factor *
                taggedSourceRepair ds).totalDegree ≤ degree d + tailBudget - 1 := by
            by_cases htailZero : tailBudget = 0
            · have hrepairZero := ih'.2 htailZero
              have hnonneg : 0 ≤ degree d + tailBudget - 1 := Nat.zero_le _
              simpa [hrepairZero] using hnonneg
            · have htailPos : 1 ≤ tailBudget := by omega
              calc
                _ ≤ (sourceSlotEmbed d.data.factor).totalDegree +
                    (taggedSourceRepair ds).totalDegree :=
                  MvPolynomial.totalDegree_mul _ _
                _ ≤ degree d + (tailBudget - 1) :=
                  Nat.add_le_add
                    (sourceSlotEmbed_totalDegree_le d.data.factor |>.trans hfactorD)
                    ih'.1
                _ ≤ degree d + tailBudget - 1 := by omega
          change ((MvPolynomial.X (Sum.inr d.coordinate) : Poly (Sum (Fin n) (Fin n))) *
              sourceSlotEmbed d.data.quotient *
              sourceSlotEmbed (taggedReductionProduct ds) +
              sourceSlotEmbed d.data.factor * taggedSourceRepair ds).totalDegree ≤
            ((d :: ds).map degree).sum - 1
          rw [hbudget]
          calc
            _ ≤ max
                ((MvPolynomial.X (Sum.inr d.coordinate) *
                    sourceSlotEmbed d.data.quotient *
                    sourceSlotEmbed (taggedReductionProduct ds)).totalDegree)
                ((sourceSlotEmbed d.data.factor * taggedSourceRepair ds).totalDegree) :=
              MvPolynomial.totalDegree_add _ _
            _ ≤ degree d + tailBudget - 1 := max_le hfirst hsecond
      · intro htotalZero
        have hd0 : degree d = 0 := by simp [hbudget] at htotalZero; omega
        have htailZero : tailBudget = 0 := by simp [hbudget] at htotalZero; omega
        rcases hzeroD hd0 with ⟨hfactorOne, hquotZero⟩
        have hrepairZero := ih'.2 htailZero
        simp [taggedSourceRepair, hfactorOne, hquotZero, hrepairZero]

private theorem groupedTermDegree_budget_eq_length {n : ℕ}
    (term : List (Literal n)) :
    ((groupedTermFactorData term).map
      (fun d => groupedCoordinateDegree term d.coordinate)).sum = term.length := by
  calc
    _ = ∑ i : Fin n, groupedCoordinateDegree term i := by
      simp [groupedTermFactorData, List.map_map, Finset.sum_map_toList]
    _ = term.length := groupedCoordinateDegree_sum_eq_length term

theorem expanded_term_source_repair_totalDegree_le {n : ℕ}
    (term : List (Literal n)) :
    (taggedSourceRepair (groupedTermFactorData term)).totalDegree ≤ term.length - 1 := by
  have hprops := grouped_coordinate_data_degree_properties
    (term := term)
  have hrepair := taggedSourceRepair_degree_and_zero
    (groupedTermFactorData term)
    (fun d => groupedCoordinateDegree term d.coordinate)
    (by
      intro d hd
      exact (hprops d hd).1)
    (by
      intro d hd
      exact (hprops d hd).2.1)
    (by
      intro d hd
      exact (hprops d hd).2.2.1)
    (by
      intro d hd hz
      exact (hprops d hd).2.2.2 hz)
  simpa [groupedTermDegree_budget_eq_length] using hrepair.1

def literalExpansionLengthAllowance {n m : ℕ}
    (lit : Sum (Fin n) (Fin m) × Bool) : ℕ :=
  match lit.1 with
  | Sum.inl _ => 1
  | Sum.inr _ => n

private theorem nodupFin_length_le {n : ℕ}
    (xs : List (Fin n)) (hnodup : xs.Nodup) :
    xs.length ≤ n := by
  calc
    xs.length = xs.toFinset.card :=
      (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    _ = n := by simp

private theorem nodupVariableProjection_length_le {n : ℕ}
    (term : List (Literal n))
    (hnodup : (term.map fun lit => lit.1).Nodup) :
    term.length ≤ n := by
  calc
    term.length = (term.map fun lit => lit.1).length := by simp
    _ = (term.map fun lit => lit.1).toFinset.card :=
      (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    _ = n := by simp

private theorem internal_auxiliaryTerm_length_le {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s) (j : Fin m)
    (term : List (Literal n)) (hterm : term ∈ Q.terms j) :
    term.length ≤ n :=
  nodupVariableProjection_length_le term
    (Q.squareFreeByVariable j term hterm)

private theorem literalExpansionLiteralTerms_length_le {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (lit : Sum (Fin n) (Fin m) × Bool)
    (part : List (Literal n))
    (hpart : part ∈ literalExpansionLiteralTerms Q lit) :
    part.length ≤ literalExpansionLengthAllowance lit := by
  cases hatom : lit.1 with
  | inl i =>
      simp [literalExpansionLiteralTerms, hatom] at hpart
      subst part
      simp [literalExpansionLengthAllowance, hatom]
  | inr j =>
      by_cases hneg : lit.2
      · simp only [literalExpansionLiteralTerms, hatom, hneg] at hpart
        simp only [literalExpansionLengthAllowance, hatom]
        rcases List.mem_cons.mp hpart with hnil | hterm
        · simp [hnil]
        · exact internal_auxiliaryTerm_length_le Q j part hterm
      · simp only [literalExpansionLiteralTerms, hatom, hneg] at hpart
        simp only [literalExpansionLengthAllowance, hatom]
        exact internal_auxiliaryTerm_length_le Q j part hpart

private theorem internal_expandedClauseLiteralTerm_length_bound {n m s w : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (clause : List (Sum (Fin n) (Fin m) × Bool))
    (hnodup : (ordinaryClauseVariables clause).Nodup)
    (hwidth : auxiliaryWidth Q clause ≤ w)
    (term : List (Literal n))
    (hterm : term ∈ expandedClauseLiteralTerms Q clause) :
    term.length ≤ (w + 1) * n := by
  have hbasic : term.length ≤
      (ordinaryClauseVariables clause).length + n * auxiliaryWidth Q clause := by
    induction clause generalizing term with
    | nil =>
        have hnil : term = [] := by
          simpa [expandedClauseLiteralTerms, cartesianLiteralTerms] using hterm
        subst term
        simp [ordinaryClauseVariables, auxiliaryWidth, auxiliaryExpansionChoices]
    | cons lit rest ih =>
        have hchoices :
            term ∈ cartesianLiteralTerms
              (literalExpansionLiteralTerms Q lit ::
                rest.map (literalExpansionLiteralTerms Q)) := by
          simpa [expandedClauseLiteralTerms, List.map_cons] using hterm
        rcases List.mem_flatMap.mp hchoices with ⟨head, hhead, hmap⟩
        rcases List.mem_map.mp hmap with ⟨tail, htail, heq⟩
        have hnodupTail : (ordinaryClauseVariables rest).Nodup := by
          cases hatom : lit.1 with
          | inl i =>
              have hnodup' :
                  (i :: ordinaryClauseVariables rest).Nodup := by
                simpa [ordinaryClauseVariables, hatom] using hnodup
              exact (List.nodup_cons.mp hnodup').2
          | inr j =>
              simpa [ordinaryClauseVariables, hatom] using hnodup
        have hwidthTail : auxiliaryWidth Q rest ≤ w := by
          cases hatom : lit.1 with
          | inl i =>
              simpa [auxiliaryWidth, auxiliaryExpansionChoices, hatom] using hwidth
          | inr j =>
              change (auxiliaryExpansionChoices Q rest).length ≤ w
              have hwidth' :
                  (auxiliaryExpansionChoices Q rest).length + 1 ≤ w := by
                simpa [auxiliaryWidth, auxiliaryExpansionChoices, hatom] using hwidth
              omega
        have htail := ih hnodupTail hwidthTail tail htail
        have hheadLength :=
          literalExpansionLiteralTerms_length_le Q lit head hhead
        rw [← heq, List.length_append]
        cases hatom : lit.1 with
        | inl i =>
            simp [literalExpansionLengthAllowance, hatom] at hheadLength
            calc
              head.length + tail.length ≤
                  1 + ((ordinaryClauseVariables rest).length +
                    n * auxiliaryWidth Q rest) :=
                Nat.add_le_add hheadLength htail
              _ = (ordinaryClauseVariables (lit :: rest)).length +
                    n * auxiliaryWidth Q (lit :: rest) := by
                  simp [ordinaryClauseVariables, auxiliaryWidth,
                    auxiliaryExpansionChoices, hatom, Nat.mul_add]
                  omega
        | inr j =>
            simp [literalExpansionLengthAllowance, hatom] at hheadLength
            calc
              head.length + tail.length ≤
                  n + ((ordinaryClauseVariables rest).length +
                    n * auxiliaryWidth Q rest) :=
                Nat.add_le_add hheadLength htail
              _ = (ordinaryClauseVariables (lit :: rest)).length +
                    n * auxiliaryWidth Q (lit :: rest) := by
                  simp [ordinaryClauseVariables, auxiliaryWidth,
                    auxiliaryExpansionChoices, hatom, Nat.mul_add]
                  omega
  calc
    term.length ≤
        (ordinaryClauseVariables clause).length +
          n * auxiliaryWidth Q clause := hbasic
    _ ≤ n + n * w :=
      Nat.add_le_add (nodupFin_length_le
        (ordinaryClauseVariables clause) hnodup)
        (Nat.mul_le_mul_left n hwidth)
    _ = (w + 1) * n := by ring

private theorem list_sum_totalDegree_le {α : Type*}
    (xs : List (Poly α)) (D : ℕ)
    (hdegree : ∀ p ∈ xs, p.totalDegree ≤ D) :
    xs.sum.totalDegree ≤ D := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
      have hp : p.totalDegree ≤ D := hdegree p (by simp)
      have htail : ∀ q ∈ ps, q.totalDegree ≤ D := by
        intro q hq
        exact hdegree q (by simp [hq])
      have hps := ih htail
      change (p + ps.sum).totalDegree ≤ D
      calc
        _ ≤ max p.totalDegree ps.sum.totalDegree :=
          MvPolynomial.totalDegree_add _ _
        _ ≤ D := max_le hp hps

theorem expanded_clause_source_repair_totalDegree_le {n m s w : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (clause : List (Sum (Fin n) (Fin m) × Bool))
    (hnodup : (ordinaryClauseVariables clause).Nodup)
    (hwidth : auxiliaryWidth Q clause ≤ w) :
    (expandedClauseSourceRepair Q clause).totalDegree ≤ (w + 1) * n - 1 := by
  exact list_sum_totalDegree_le
    ((expandedClauseLiteralTerms Q clause).map fun term =>
      taggedSourceRepair (groupedTermFactorData term))
    ((w + 1) * n - 1)
    (by
      intro p hp
      rcases List.mem_map.mp hp with ⟨term, hterm, rfl⟩
      have htermDegree := expanded_term_source_repair_totalDegree_le term
      have htermLength := internal_expandedClauseLiteralTerm_length_bound
        Q clause hnodup hwidth term hterm
      omega)

theorem auxiliaryBooleanSlotLiteralTerms_sum {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s) (j : Fin m) :
    ((auxiliaryBooleanSlotLiteralTerms Q j).map
      (literalProduct (fun i => MvPolynomial.X i))).sum =
      (sqfAuxiliaryPolynomial Q j) ^ 2 + sqfAuxiliaryPolynomial Q j := by
  let terms := Q.terms j
  let f := literalProduct (fun i : Fin n => MvPolynomial.X i)
  have hpair :
      ((terms.flatMap fun left =>
        terms.map fun right => left ++ right).map f).sum =
        (terms.map f).sum * (terms.map f).sum := by
    rw [sum_map_flatMap]
    calc
      _ = (terms.map fun left => f left * (terms.map f).sum).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro left hleft
        have hmap :
            (terms.map fun right => left ++ right).map f =
              terms.map fun tail =>
                literalProduct (fun i => MvPolynomial.X i) (left ++ tail) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro tail htail
          rfl
        rw [hmap]
        exact sum_map_product_append terms left
      _ = _ := list_sum_map_mul_right_fun terms f _
  have hpoly : (terms.map f).sum = sqfAuxiliaryPolynomial Q j := by
    simp [f, terms, sqfAuxiliaryPolynomial, auxiliaryPolynomial, xorProductSum,
      AuxiliaryExpressionData.toLegacy]
  change (((terms.flatMap fun left =>
      terms.map fun right => left ++ right) ++ terms).map f).sum =
      (sqfAuxiliaryPolynomial Q j) ^ 2 + sqfAuxiliaryPolynomial Q j
  rw [List.map_append, List.sum_append, hpair, hpoly]
  ring

theorem auxiliaryBooleanSlotLiteralTerms_length_le {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s) (j : Fin m) :
    (auxiliaryBooleanSlotLiteralTerms Q j).length ≤ s ^ 2 + s := by
  have hterms := Q.termBound j
  have hcount :
      (auxiliaryBooleanSlotLiteralTerms Q j).length =
        (Q.terms j).length * (Q.terms j).length + (Q.terms j).length := by
    simp [auxiliaryBooleanSlotLiteralTerms, List.length_flatMap]
  calc
    (auxiliaryBooleanSlotLiteralTerms Q j).length =
        (Q.terms j).length * (Q.terms j).length + (Q.terms j).length := hcount
    _ ≤ s * s + s := by
      exact Nat.add_le_add (Nat.mul_le_mul hterms hterms) hterms
    _ = s ^ 2 + s := by ring

private theorem internal_auxiliaryBooleanSlotTerm_length_le {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s) (j : Fin m)
    (term : List (Literal n))
    (hterm : term ∈ auxiliaryBooleanSlotLiteralTerms Q j) :
    term.length ≤ 2 * n := by
  rcases List.mem_append.mp hterm with hpair | hsingle
  · rcases List.mem_flatMap.mp hpair with ⟨left, hleft, hmap⟩
    rcases List.mem_map.mp hmap with ⟨right, hright, heq⟩
    have hleftLength := internal_auxiliaryTerm_length_le Q j left hleft
    have hrightLength := internal_auxiliaryTerm_length_le Q j right hright
    calc
      term.length = (left ++ right).length := by rw [← heq]
      _ = left.length + right.length := List.length_append
      _ ≤ n + n := Nat.add_le_add hleftLength hrightLength
      _ = 2 * n := by omega
  · calc
      term.length ≤ n := internal_auxiliaryTerm_length_le Q j term hsingle
      _ ≤ 2 * n := by omega

def auxiliaryBooleanSlotSourceRepair {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s) (j : Fin m) :
    Poly (Sum (Fin n) (Fin n)) :=
  ((auxiliaryBooleanSlotLiteralTerms Q j).map fun term =>
    taggedSourceRepair (groupedTermFactorData term)).sum

def auxiliaryBooleanSlotLocalReplacement {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s) (j : Fin m) : Poly (Fin n) :=
  ((auxiliaryBooleanSlotLiteralTerms Q j).map fun term =>
    taggedReductionProduct (groupedTermFactorData term)).sum

theorem auxiliary_boolean_slot_source_repair_zero {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s) (j : Fin m) :
    MvPolynomial.aeval BooleanLift.sourceZeroMap
      (auxiliaryBooleanSlotSourceRepair Q j) = 0 := by
  unfold auxiliaryBooleanSlotSourceRepair
  exact sum_expanded_repairs_zero (auxiliaryBooleanSlotLiteralTerms Q j)

theorem auxiliary_boolean_slot_source_repair_boolean {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s) (j : Fin m) :
    MvPolynomial.aeval BooleanLift.sourceBooleanMap
      (auxiliaryBooleanSlotSourceRepair Q j) =
      (sqfAuxiliaryPolynomial Q j) ^ 2 + sqfAuxiliaryPolynomial Q j +
        auxiliaryBooleanSlotLocalReplacement Q j := by
  unfold auxiliaryBooleanSlotSourceRepair auxiliaryBooleanSlotLocalReplacement
  rw [sourceBooleanAEval_list_sum
    (fun term => taggedSourceRepair (groupedTermFactorData term))
    (auxiliaryBooleanSlotLiteralTerms Q j)]
  calc
    ((auxiliaryBooleanSlotLiteralTerms Q j).map fun term =>
        MvPolynomial.aeval BooleanLift.sourceBooleanMap
          (taggedSourceRepair (groupedTermFactorData term))).sum =
      ((auxiliaryBooleanSlotLiteralTerms Q j).map fun term =>
        literalProduct (fun i => MvPolynomial.X i) term +
          taggedReductionProduct (groupedTermFactorData term)).sum := by
            apply congrArg List.sum
            apply List.map_congr_left
            intro term hterm
            calc
              MvPolynomial.aeval BooleanLift.sourceBooleanMap
                  (taggedSourceRepair (groupedTermFactorData term)) =
                taggedGeneratorCorrection (groupedTermFactorData term) :=
                  groupedTermSourceRepair_maps_boolean term
              _ = taggedFactorProduct (groupedTermFactorData term) +
                  taggedReductionProduct (groupedTermFactorData term) :=
                    (tagged_coordinate_telescope _).symm
              _ = literalProduct (fun i => MvPolynomial.X i) term +
                  taggedReductionProduct (groupedTermFactorData term) := by
                    rw [expanded_term_factorization]
    _ = ((auxiliaryBooleanSlotLiteralTerms Q j).map
          (literalProduct (fun i => MvPolynomial.X i))).sum +
        ((auxiliaryBooleanSlotLiteralTerms Q j).map fun term =>
          taggedReductionProduct (groupedTermFactorData term)).sum := by
          rw [list_sum_map_add]
    _ = (sqfAuxiliaryPolynomial Q j) ^ 2 + sqfAuxiliaryPolynomial Q j +
        ((auxiliaryBooleanSlotLiteralTerms Q j).map fun term =>
          taggedReductionProduct (groupedTermFactorData term)).sum := by
          rw [auxiliaryBooleanSlotLiteralTerms_sum]

private theorem auxiliary_boolean_slot_local_replacement_degreeOf_le_one
    {n m s : ℕ} (Q : AuxiliaryExpressionData n m s)
    (j : Fin m) (i : Fin n) :
    (auxiliaryBooleanSlotLocalReplacement Q j).degreeOf i ≤ 1 := by
  unfold auxiliaryBooleanSlotLocalReplacement
  apply list_sum_degreeOf_le_one
  intro p hp
  rcases List.mem_map.mp hp with ⟨term, hterm, rfl⟩
  exact groupedTermReductionProduct_degreeOf_le_one term i

private theorem auxiliary_boolean_slot_local_replacement_eval
    {n m s : ℕ} (Q : AuxiliaryExpressionData n m s)
    (j : Fin m) (a : Fin n → K) :
    MvPolynomial.aeval a (auxiliaryBooleanSlotLocalReplacement Q j) =
      MvPolynomial.aeval a
        ((sqfAuxiliaryPolynomial Q j) ^ 2 + sqfAuxiliaryPolynomial Q j) := by
  unfold auxiliaryBooleanSlotLocalReplacement
  change MvPolynomial.eval a
      ((auxiliaryBooleanSlotLiteralTerms Q j).map fun term =>
        taggedReductionProduct (groupedTermFactorData term)).sum =
    MvPolynomial.eval a
      ((sqfAuxiliaryPolynomial Q j) ^ 2 + sqfAuxiliaryPolynomial Q j)
  rw [targetEval_list_sum]
  calc
    ((auxiliaryBooleanSlotLiteralTerms Q j).map fun term =>
        MvPolynomial.aeval a
          (taggedReductionProduct (groupedTermFactorData term))).sum =
      ((auxiliaryBooleanSlotLiteralTerms Q j).map fun term =>
        MvPolynomial.aeval a (literalProduct (fun i => MvPolynomial.X i) term)).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro term hterm
          exact groupedTermReductionProduct_eval_eq a term
    _ = MvPolynomial.aeval a
          ((auxiliaryBooleanSlotLiteralTerms Q j).map
            (literalProduct (fun i => MvPolynomial.X i))).sum :=
          (targetEval_list_sum a
            (literalProduct (fun i => MvPolynomial.X i))
            (auxiliaryBooleanSlotLiteralTerms Q j)).symm
    _ = MvPolynomial.aeval a
          ((sqfAuxiliaryPolynomial Q j) ^ 2 + sqfAuxiliaryPolynomial Q j) := by
          rw [auxiliaryBooleanSlotLiteralTerms_sum]

theorem auxiliary_boolean_slot_local_replacement_zero {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s) (j : Fin m) :
    auxiliaryBooleanSlotLocalReplacement Q j = 0 := by
  apply multilinear_zero_of_boolean_eval
  · intro i
    exact auxiliary_boolean_slot_local_replacement_degreeOf_le_one Q j i
  · intro a
    have heval := auxiliary_boolean_slot_local_replacement_eval Q j a
    have hlocal :
        MvPolynomial.eval a (auxiliaryBooleanSlotLocalReplacement Q j) =
          MvPolynomial.eval a
            ((sqfAuxiliaryPolynomial Q j) ^ 2 + sqfAuxiliaryPolynomial Q j) := by
      simpa using heval
    rw [hlocal, map_add, map_pow]
    exact zmod_two_idempotent _

theorem explicit_auxiliary_boolean_slot_source_identity {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s) (j : Fin m) :
    MvPolynomial.aeval BooleanLift.sourceBooleanMap
      (auxiliaryBooleanSlotSourceRepair Q j) =
      (sqfAuxiliaryPolynomial Q j) ^ 2 + sqfAuxiliaryPolynomial Q j := by
  rw [auxiliary_boolean_slot_source_repair_boolean,
    auxiliary_boolean_slot_local_replacement_zero]
  simp

theorem auxiliary_boolean_slot_source_repair_totalDegree_le {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s) (j : Fin m) :
    (auxiliaryBooleanSlotSourceRepair Q j).totalDegree ≤ 2 * n - 1 := by
  unfold auxiliaryBooleanSlotSourceRepair
  exact list_sum_totalDegree_le
    ((auxiliaryBooleanSlotLiteralTerms Q j).map fun term =>
      taggedSourceRepair (groupedTermFactorData term))
    (2 * n - 1)
    (by
      intro p hp
      rcases List.mem_map.mp hp with ⟨term, hterm, rfl⟩
      have hrepair := expanded_term_source_repair_totalDegree_le term
      have hlength := internal_auxiliaryBooleanSlotTerm_length_le Q j term hterm
      omega)

def LocalFactorCircuit.eval {α : Type*} : LocalFactorCircuit α → Poly α
  | .input p => p
  | .add p q => p.eval + q.eval
  | .mul p q => p.eval * q.eval

def LocalFactorCircuit.nodeCount {α : Type*} : LocalFactorCircuit α → ℕ
  | .input _ => 1
  | .add p q => 1 + p.nodeCount + q.nodeCount
  | .mul p q => 1 + p.nodeCount + q.nodeCount

theorem polynomialPowerCircuit_eval {α : Type*}
    (base : LocalFactorCircuit α) (k : ℕ) :
    (polynomialPowerCircuit base k).eval = base.eval ^ k := by
  induction k with
  | zero => simp [polynomialPowerCircuit, LocalFactorCircuit.eval]
  | succ k ih =>
      simpa [polynomialPowerCircuit, LocalFactorCircuit.eval, ih,
        pow_succ, mul_comm]

theorem polynomialPowerCircuit_nodeCount {α : Type*}
    (base : LocalFactorCircuit α) (k : ℕ) :
    (polynomialPowerCircuit base k).nodeCount =
      1 + k * (base.nodeCount + 1) := by
  induction k with
  | zero => simp [polynomialPowerCircuit, LocalFactorCircuit.nodeCount]
  | succ k ih =>
      simp only [polynomialPowerCircuit, LocalFactorCircuit.nodeCount, ih]
      rw [Nat.succ_mul]
      omega

theorem coordinateFactorCircuitOne_eval (u v : ℕ) :
    (coordinateFactorCircuitOne u v).eval =
      coordinateFactor (MvPolynomial.X (0 : Fin 1)) u v := by
  simp [coordinateFactorCircuitOne, LocalFactorCircuit.eval,
    polynomialPowerCircuit_eval, coordinateFactor]

theorem coordinateFactorCircuitOne_nodeCount (u v : ℕ) :
    (coordinateFactorCircuitOne u v).nodeCount = 3 + 2 * u + 4 * v := by
  simp [coordinateFactorCircuitOne, LocalFactorCircuit.nodeCount,
    polynomialPowerCircuit_nodeCount]
  omega

theorem coordinateReductionCircuitOne_eval (u v : ℕ) :
    (coordinateReductionCircuitOne u v).eval =
      coordinateReduction (MvPolynomial.X (0 : Fin 1)) u v := by
  by_cases hu : u = 0 <;> by_cases hv : v = 0 <;>
    simp [coordinateReductionCircuitOne, coordinateReduction,
      LocalFactorCircuit.eval, polynomialPowerCircuit_eval, hu, hv]

theorem coordinateReductionCircuitOne_nodeCount_le (u v : ℕ) :
    (coordinateReductionCircuitOne u v).nodeCount ≤ 5 := by
  by_cases hu : u = 0 <;> by_cases hv : v = 0 <;>
    simp [coordinateReductionCircuitOne, LocalFactorCircuit.nodeCount,
      polynomialPowerCircuit_nodeCount, hu, hv] <;> omega

theorem geometricQuotientCircuitOne_eval
    (base : LocalFactorCircuit (Fin 1)) (k : ℕ) :
    (geometricQuotientCircuitOne base k).eval =
      geometricQuotient base.eval k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      cases k with
      | zero => rfl
      | succ k =>
          cases k with
          | zero => rfl
          | succ k =>
              simp only [geometricQuotientCircuitOne, LocalFactorCircuit.eval,
                geometricQuotient]
              rw [ih (k + 1) (by omega), polynomialPowerCircuit_eval]

private theorem geometricQuotientCircuitOne_nodeCount_le
    (base : LocalFactorCircuit (Fin 1)) (k : ℕ) :
    (geometricQuotientCircuitOne base k).nodeCount ≤
      1 + 2 * k + k ^ 2 * (base.nodeCount + 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      cases k with
      | zero =>
          simp [geometricQuotientCircuitOne, LocalFactorCircuit.nodeCount]
      | succ k =>
          cases k with
          | zero =>
              simp [geometricQuotientCircuitOne, LocalFactorCircuit.nodeCount]
              omega
          | succ k =>
              have hprev := ih (k + 1) (by omega)
              have hpow := polynomialPowerCircuit_nodeCount base k
              have hcoef : (k + 1) ^ 2 + k ≤ (k + 2) ^ 2 := by nlinarith
              have hmul := Nat.mul_le_mul_left (base.nodeCount + 1) hcoef
              have hmul' : (base.nodeCount + 1) *
                  ((k + 1) ^ 2 + k) ≤
                  (base.nodeCount + 1) * (k + 2) ^ 2 := hmul
              simp only [geometricQuotientCircuitOne,
                LocalFactorCircuit.nodeCount]
              rw [hpow]
              calc
                1 + (geometricQuotientCircuitOne base (k + 1)).nodeCount +
                    (1 + k * (base.nodeCount + 1)) =
                  (1 + (geometricQuotientCircuitOne base (k + 1)).nodeCount) +
                    (1 + k * (base.nodeCount + 1)) := by omega
                _ ≤ (1 + (1 + 2 * (k + 1) +
                    (k + 1) ^ 2 * (base.nodeCount + 1))) +
                    (1 + k * (base.nodeCount + 1)) := by
                      exact Nat.add_le_add_right
                        (Nat.add_le_add_left hprev 1) _
                _ = 5 + 2 * k +
                    (base.nodeCount + 1) * ((k + 1) ^ 2 + k) := by ring
                _ ≤ 5 + 2 * k +
                    (base.nodeCount + 1) * (k + 2) ^ 2 :=
                      Nat.add_le_add_left hmul' _
                _ = 1 + 2 * (k + 2) +
                    (k + 2) ^ 2 * (base.nodeCount + 1) := by ring

theorem coordinateQuotientCircuitOne_eval (u v : ℕ) :
    (coordinateQuotientCircuitOne u v).eval =
      coordinateQuotient (MvPolynomial.X (0 : Fin 1)) u v := by
  by_cases hu : u = 0
  · subst u
    by_cases hv1 : v ≤ 1
    · simp [coordinateQuotientCircuitOne, coordinateQuotient,
        LocalFactorCircuit.eval, hv1]
    · have hv : 2 ≤ v := by omega
      simp [coordinateQuotientCircuitOne, coordinateQuotient,
        LocalFactorCircuit.eval, geometricQuotientCircuitOne_eval,
        hv1, Nat.not_le_of_lt (by omega : 1 < v)]
  · by_cases hv : v = 0
    · subst v
      by_cases hu1 : u ≤ 1
      · simp [coordinateQuotientCircuitOne, coordinateQuotient,
          LocalFactorCircuit.eval, hu, hu1]
      · have hu' : 2 ≤ u := by omega
        simp [coordinateQuotientCircuitOne, coordinateQuotient,
          LocalFactorCircuit.eval, geometricQuotientCircuitOne_eval,
          hu, hu1, Nat.not_le_of_lt (by omega : 1 < u)]
    · simp [coordinateQuotientCircuitOne, coordinateQuotient,
        LocalFactorCircuit.eval, polynomialPowerCircuit_eval, hu, hv]

theorem coordinateQuotientCircuitOne_nodeCount_le (u v : ℕ) :
    (coordinateQuotientCircuitOne u v).nodeCount ≤
      1 + 2 * (u + v) + (u + v) ^ 2 * 4 := by
  by_cases hu : u = 0
  · subst u
    by_cases hvsmall : v ≤ 1
    · simp [coordinateQuotientCircuitOne, LocalFactorCircuit.nodeCount,
        hvsmall] <;> omega
    · have hgeom := geometricQuotientCircuitOne_nodeCount_le
        (.add (.input 1) (.input (MvPolynomial.X (0 : Fin 1)))) v
      have hbase :
          (.add (.input 1) (.input (MvPolynomial.X (0 : Fin 1))) :
            LocalFactorCircuit (Fin 1)).nodeCount = 3 := by
        simp [LocalFactorCircuit.nodeCount]
      simpa [coordinateQuotientCircuitOne, hvsmall, hbase] using hgeom
  · by_cases hv : v = 0
    · subst v
      by_cases huSmall : u ≤ 1
      · simp [coordinateQuotientCircuitOne, hu, huSmall,
          LocalFactorCircuit.nodeCount] <;> omega
      · have hgeom := geometricQuotientCircuitOne_nodeCount_le
          (.input (MvPolynomial.X (0 : Fin 1))) u
        have hbase :
            (.input (MvPolynomial.X (0 : Fin 1)) :
              LocalFactorCircuit (Fin 1)).nodeCount = 1 := by
          simp [LocalFactorCircuit.nodeCount]
        have hcoef : u ^ 2 * 2 ≤ u ^ 2 * 4 :=
          Nat.mul_le_mul_left (u ^ 2) (by omega)
        have hbound : 1 + 2 * u + u ^ 2 * 2 ≤
            1 + 2 * u + u ^ 2 * 4 :=
          Nat.add_le_add_left hcoef _
        have hgeom' : (geometricQuotientCircuitOne
            (.input (MvPolynomial.X (0 : Fin 1))) u).nodeCount ≤
            1 + 2 * u + u ^ 2 * 4 := hgeom.trans hbound
        simpa [coordinateQuotientCircuitOne, hu, huSmall, hbase] using hgeom'
    · have hu0 : 1 ≤ u := by omega
      have hv0 : 1 ≤ v := by omega
      simp only [coordinateQuotientCircuitOne, if_neg hu, if_neg hv,
        LocalFactorCircuit.nodeCount]
      rw [polynomialPowerCircuit_nodeCount, polynomialPowerCircuit_nodeCount]
      simp [LocalFactorCircuit.nodeCount]
      have huSub : u - 1 + 1 = u := Nat.sub_add_cancel hu0
      have hvSub : v - 1 + 1 = v := Nat.sub_add_cancel hv0
      have hsumOne : u + v ≤ (u + v) ^ 2 := by
        calc
          u + v = (u + v) * 1 := by simp
          _ ≤ (u + v) * (u + v) :=
            Nat.mul_le_mul_left _ (by omega)
          _ = (u + v) ^ 2 := by ring
      calc
        _ ≤ 1 + 2 * (u + v) + 4 * (u + v) := by omega
        _ ≤ 1 + 2 * (u + v) + (u + v) ^ 2 * 4 := by
          have hquad : 4 * (u + v) ≤ (u + v) ^ 2 * 4 := by
            calc
              4 * (u + v) ≤ 4 * ((u + v) ^ 2) :=
                Nat.mul_le_mul_left 4 hsumOne
              _ = (u + v) ^ 2 * 4 := by ring
          omega

theorem LocalFactorCircuit.mapInputs_eval {α β : Type*}
    (φ : Poly α →+* Poly β) (c : LocalFactorCircuit α) :
    (mapInputs φ c).eval = φ c.eval := by
  induction c with
  | input p => rfl
  | add p q hp hq => simp [mapInputs, LocalFactorCircuit.eval, hp, hq]
  | mul p q hp hq => simp [mapInputs, LocalFactorCircuit.eval, hp, hq]

theorem LocalFactorCircuit.mapInputs_nodeCount {α β : Type*}
    (φ : Poly α →+* Poly β) (c : LocalFactorCircuit α) :
    (mapInputs φ c).nodeCount = c.nodeCount := by
  induction c with
  | input p => rfl
  | add p q hp hq => simp [mapInputs, LocalFactorCircuit.nodeCount, hp, hq]
  | mul p q hp hq => simp [mapInputs, LocalFactorCircuit.nodeCount, hp, hq]

theorem coordinateFactorCircuitAt_eval {n : ℕ} (i : Fin n) (u v : ℕ) :
    (coordinateFactorCircuitAt i u v).eval =
      (coordinateFactorDataAt i u v).factor := by
  rw [coordinateFactorCircuitAt, LocalFactorCircuit.mapInputs_eval,
    coordinateFactorCircuitOne_eval]
  simp [coordinateFactorDataAt, mapFactorData, coordinateEmbedding,
    coordinateFactorData, coordinateFactor, coordinatePolynomialAt]

theorem coordinateReductionCircuitAt_eval {n : ℕ} (i : Fin n) (u v : ℕ) :
    (coordinateReductionCircuitAt i u v).eval =
      (coordinateFactorDataAt i u v).reduction := by
  rw [coordinateReductionCircuitAt, LocalFactorCircuit.mapInputs_eval,
    coordinateReductionCircuitOne_eval]
  simp [coordinateFactorDataAt, mapFactorData, coordinateEmbedding,
    coordinateFactorData, coordinateReduction]

theorem coordinateQuotientCircuitAt_eval {n : ℕ} (i : Fin n) (u v : ℕ) :
    (coordinateQuotientCircuitAt i u v).eval =
      (coordinateFactorDataAt i u v).quotient := by
  rw [coordinateQuotientCircuitAt, LocalFactorCircuit.mapInputs_eval,
    coordinateQuotientCircuitOne_eval]
  simp [coordinateFactorDataAt, mapFactorData, coordinateEmbedding,
    coordinateFactorData, coordinateQuotient]

theorem coordinateFactorCircuitAt_nodeCount {n : ℕ}
    (i : Fin n) (u v : ℕ) :
    (coordinateFactorCircuitAt i u v).nodeCount = 3 + 2 * u + 4 * v := by
  simp [coordinateFactorCircuitAt, LocalFactorCircuit.mapInputs_nodeCount,
    coordinateFactorCircuitOne_nodeCount]

theorem coordinateReductionCircuitAt_nodeCount_le {n : ℕ}
    (i : Fin n) (u v : ℕ) :
    (coordinateReductionCircuitAt i u v).nodeCount ≤ 5 := by
  simp [coordinateReductionCircuitAt, LocalFactorCircuit.mapInputs_nodeCount,
    coordinateReductionCircuitOne_nodeCount_le]

theorem coordinateQuotientCircuitAt_nodeCount_le {n : ℕ}
    (i : Fin n) (u v : ℕ) :
    (coordinateQuotientCircuitAt i u v).nodeCount ≤
      1 + 2 * (u + v) + (u + v) ^ 2 * 4 := by
  simp [coordinateQuotientCircuitAt, LocalFactorCircuit.mapInputs_nodeCount,
    coordinateQuotientCircuitOne_nodeCount_le]

theorem cartesianLiteralTerms_length
    {n : ℕ} (choices : List (List (List (Literal n)))) :
    (cartesianLiteralTerms choices).length =
      (choices.map List.length).prod := by
  induction choices with
  | nil => simp [cartesianLiteralTerms]
  | cons terms rest ih =>
      simp [cartesianLiteralTerms, List.length_flatMap, ih]

theorem literalExpansionLiteralTerms_length {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (lit : Sum (Fin n) (Fin m) × Bool) :
    (literalExpansionLiteralTerms Q lit).length =
      (literalExpansionChoices Q lit).length := by
  simpa only [List.length_map] using
    congrArg List.length (literalExpansionLiteralTerms_products Q lit)

theorem expandedClauseLiteralTerms_length_eq_count {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (clause : List (Sum (Fin n) (Fin m) × Bool)) :
    (expandedClauseLiteralTerms Q clause).length =
      clauseExpansionTermCount Q clause := by
  rw [expandedClauseLiteralTerms, cartesianLiteralTerms_length]
  unfold clauseExpansionTermCount
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro lit hlit
  exact literalExpansionLiteralTerms_length Q lit

private theorem literalFactor_totalDegree_le_one {n : ℕ}
    (lit : Literal n) :
    (literalFactor (fun i : Fin n => MvPolynomial.X i) lit).totalDegree ≤ 1 := by
  by_cases hsign : lit.2
  · simp only [literalFactor, if_pos hsign]
    calc
      _ ≤ max ((1 : Poly (Fin n)).totalDegree)
          (MvPolynomial.X lit.1).totalDegree :=
        MvPolynomial.totalDegree_add _ _
      _ ≤ 1 := max_le (by simp) (by simp)
  · simp only [literalFactor, if_neg hsign]
    simp

private theorem literalProduct_totalDegree_le_length {n : ℕ}
    (term : List (Literal n)) :
    (literalProduct (fun i => MvPolynomial.X i) term).totalDegree ≤ term.length := by
  induction term with
  | nil => simp [literalProduct]
  | cons lit rest ih =>
      change (literalFactor (fun i => MvPolynomial.X i) lit *
        literalProduct (fun i => MvPolynomial.X i) rest).totalDegree ≤
          (lit :: rest).length
      calc
        _ ≤ (literalFactor (fun i => MvPolynomial.X i) lit).totalDegree +
            (literalProduct (fun i => MvPolynomial.X i) rest).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
        _ ≤ 1 + rest.length :=
          Nat.add_le_add (literalFactor_totalDegree_le_one lit) ih
        _ = (lit :: rest).length := by simp; omega

private theorem sqfAuxiliaryPolynomial_totalDegree_le_n {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s) (j : Fin m) :
    (sqfAuxiliaryPolynomial Q j).totalDegree ≤ n := by
  unfold sqfAuxiliaryPolynomial auxiliaryPolynomial xorProductSum
  change ((Q.terms j).map
    (literalProduct (fun i => MvPolynomial.X i))).sum.totalDegree ≤ n
  apply list_sum_totalDegree_le
  intro p hp
  rcases List.mem_map.mp hp with ⟨term, hterm, rfl⟩
  exact (literalProduct_totalDegree_le_length term).trans
    (internal_auxiliaryTerm_length_le Q j term hterm)

/-- The explicit ordinary substitution for a bounded XOR-of-products gate,
embedded in the source-polynomial ring while leaving the original variables
as their source variables. -/
def cnfPullbackAuxiliarySourceImage {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s) (j : Fin m) :
    Poly (Sum (Fin n) (Fin n)) :=
  MvPolynomial.aeval
    (fun i : Fin n =>
      (MvPolynomial.X (Sum.inl i) : Poly (Sum (Fin n) (Fin n))))
    (sqfAuxiliaryPolynomial Q j)

theorem cnfPullbackAuxiliarySourceImage_totalDegree_le {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s) (j : Fin m) :
    (cnfPullbackAuxiliarySourceImage Q j).totalDegree ≤ n := by
  unfold cnfPullbackAuxiliarySourceImage
  calc
    _ ≤ (sqfAuxiliaryPolynomial Q j).totalDegree :=
      aeval_X_rename_totalDegree_le Sum.inl _
    _ ≤ n := sqfAuxiliaryPolynomial_totalDegree_le_n Q j

end
end P06CNFPullback

namespace P06CNFPullback

noncomputable section
open MvPolynomial

def specializeVariables {n m : ℕ} (aux : Fin m → Poly (Fin n)) :
    ExtendedVariables n m → Poly (Fin n) :=
  Sum.elim X aux

def pullbackVariables {n m k q : ℕ} (aux : Fin m → Poly (Fin n))
    (slots : Fin q → Poly (OriginalSource n k)) :
    ExtendedSource n m q → Poly (OriginalSource n k) :=
  Sum.elim
    (Sum.elim (fun i => X (Sum.inl i)) (fun j => rename Sum.inl (aux j)))
    slots

def pulledCertificate {n m k q : ℕ} (aux : Fin m → Poly (Fin n))
    (slots : Fin q → Poly (OriginalSource n k))
    (proof : Poly (ExtendedSource n m q)) : Poly (OriginalSource n k) :=
  aeval (pullbackVariables aux slots) proof

/-- Every extended-source polynomial with the two IPS identities remains an
IPS certificate after exact local substitutions. -/
theorem global_pullback_identities {n m k q : ℕ}
    (original : Fin k → Poly (Fin n))
    (extended : Fin q → Poly (ExtendedVariables n m))
    (aux : Fin m → Poly (Fin n)) (slots : Fin q → Poly (OriginalSource n k))
    (proof : Poly (ExtendedSource n m q))
    (hzero : aeval extendedZeroMap proof = 0)
    (hvalid : aeval (extendedFilledMap extended) proof = 1)
    (hslotsZero : ∀ j, aeval originalZeroMap (slots j) = 0)
    (hslotsFilled : ∀ j, aeval (originalFilledMap original) (slots j) =
      aeval (specializeVariables aux) (extended j)) :
    aeval originalZeroMap (pulledCertificate aux slots proof) = 0 ∧
    aeval (originalFilledMap original) (pulledCertificate aux slots proof) = 1 := by
  have hzeroFun :
      (fun z => aeval originalZeroMap (pullbackVariables aux slots z)) =
      (fun z => aeval (specializeVariables aux) (extendedZeroMap z)) := by
    funext z
    cases z with
    | inl x =>
        cases x with
        | inl i => simp [originalZeroMap, pullbackVariables, extendedZeroMap,
            specializeVariables]
        | inr j => simp [originalZeroMap, pullbackVariables, extendedZeroMap,
            specializeVariables, MvPolynomial.aeval_rename, Function.comp_def,
            MvPolynomial.aeval_X_left_apply]
    | inr j => simpa [pullbackVariables, extendedZeroMap] using hslotsZero j
  have hfilledFun :
      (fun z => aeval (originalFilledMap original) (pullbackVariables aux slots z)) =
      (fun z => aeval (specializeVariables aux) (extendedFilledMap extended z)) := by
    funext z
    cases z with
    | inl x =>
        cases x with
        | inl i => simp [originalFilledMap, pullbackVariables, extendedFilledMap,
            specializeVariables]
        | inr j => simp [originalFilledMap, pullbackVariables, extendedFilledMap,
            specializeVariables, MvPolynomial.aeval_rename, Function.comp_def,
            MvPolynomial.aeval_X_left_apply]
    | inr j => simpa [pullbackVariables, extendedFilledMap] using hslotsFilled j
  constructor
  · unfold pulledCertificate
    rw [MvPolynomial.comp_aeval_apply, hzeroFun, ← MvPolynomial.comp_aeval_apply,
      hzero, map_zero]
  · unfold pulledCertificate
    rw [MvPolynomial.comp_aeval_apply, hfilledFun, ← MvPolynomial.comp_aeval_apply,
      hvalid, map_one]

/-- The general bounded-degree substitution result, without a linearity
assumption on the certificate or on its slot occurrences. -/
theorem arbitrary_source_substitution_degree {σ α : Type*} [Fintype σ]
    (proof : Poly σ) (sub : σ → Poly α) (D H : ℕ)
    (hH : 1 ≤ H) (hproof : proof.totalDegree ≤ D)
    (hsub : ∀ z, (sub z).totalDegree ≤ H) :
    (aeval sub proof).totalDegree ≤ D * H := by
  classical
  let E : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let ren : σ → Sum (Fin 0) (Fin (Fintype.card σ)) := fun z => Sum.inr (E z)
  let p := rename ren proof
  let x : Fin 0 → Poly α := Fin.elim0
  let y : Fin (Fintype.card σ) → Poly α := fun i => sub (E.symm i)
  have hp : p.totalDegree ≤ D := (MvPolynomial.totalDegree_rename_le ren proof).trans hproof
  have hx : ∀ i, (x i).totalDegree ≤ 1 := by intro i; exact Fin.elim0 i
  have hy : ∀ i, (y i).totalDegree ≤ H := by intro i; exact hsub (E.symm i)
  have heval : aeval (Sum.elim x y) p = aeval sub proof := by
    have hfun : Sum.elim x y ∘ ren = sub := by
      funext z
      simp [ren, y]
    dsimp [p]
    rw [MvPolynomial.aeval_rename, hfun]
  rw [← heval]
  exact source_substitution_degree_product_bound p x y D H hH hp hx hy

end
end P06CNFPullback

namespace P06CNFPullback

noncomputable section
open MvPolynomial

def extendBooleanRepair {n c : ℕ} (p : Poly (Sum (Fin n) (Fin n))) :
    Poly (OriginalSource n (n + c)) :=
  rename (Sum.elim (fun i => Sum.inl i)
    (fun i => Sum.inr (booleanSlotIndex (c := c) i))) p

theorem extendBooleanRepair_zero {n c : ℕ} (p : Poly (Sum (Fin n) (Fin n))) :
    aeval originalZeroMap (extendBooleanRepair (c := c) p) =
      aeval BooleanLift.sourceZeroMap p := by
  rw [extendBooleanRepair, MvPolynomial.aeval_rename]
  have hfun : originalZeroMap ∘ Sum.elim (fun i : Fin n => Sum.inl i)
      (fun i : Fin n => Sum.inr (booleanSlotIndex (c := c) i)) =
      BooleanLift.sourceZeroMap := by
    funext z
    cases z <;> rfl
  rw [hfun]

theorem extendBooleanRepair_filled {n c : ℕ} (old : Fin c → List (Literal n))
    (p : Poly (Sum (Fin n) (Fin n))) :
    aeval (originalFilledMap (cnfOriginalGenerators old))
      (extendBooleanRepair (c := c) p) = aeval BooleanLift.sourceBooleanMap p := by
  rw [extendBooleanRepair, MvPolynomial.aeval_rename]
  have hfun : originalFilledMap (cnfOriginalGenerators old) ∘
      Sum.elim (fun i : Fin n => Sum.inl i)
        (fun i : Fin n => Sum.inr (booleanSlotIndex (c := c) i)) =
      BooleanLift.sourceBooleanMap := by
    funext z
    cases z with
    | inl i => rfl
    | inr i => simp [originalFilledMap, cnfOriginalGenerators, booleanSlotIndex,
        BooleanLift.sourceBooleanMap]
  rw [hfun]

theorem rawClausePolynomial_specialize {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (clause : List (ExtendedVariables n m × Bool)) :
    aeval (specializeVariables (sqfAuxiliaryPolynomial Q)) (rawClausePolynomial clause) =
      sqfSpecializedClausePolynomial Q clause := by
  induction clause with
  | nil => simp [rawClausePolynomial, sqfSpecializedClausePolynomial,
      specializedClausePolynomial]
  | cons lit rest ih =>
      have ih' : aeval (Sum.elim X (sqfAuxiliaryPolynomial Q))
          (rest.map fun v => if v.2 then 1 + (X v.1 : Poly (ExtendedVariables n m))
            else X v.1).prod =
          (rest.map (specializedLiteral Q.toLegacy)).prod := by
        simpa [specializeVariables, rawClausePolynomial, sqfSpecializedClausePolynomial,
          specializedClausePolynomial] using ih
      cases lit with
      | mk v sign =>
          cases v with
          | inl i =>
              cases sign <;> simp [rawClausePolynomial, sqfSpecializedClausePolynomial,
                specializedClausePolynomial, specializedLiteral, specializeVariables, ih']
          | inr j =>
              cases sign <;> simp [rawClausePolynomial, sqfSpecializedClausePolynomial,
                specializedClausePolynomial, specializedLiteral, sqfAuxiliaryPolynomial,
                specializeVariables, ih']

def concreteSlotRepair {n m c s : ℕ} (Q : AuxiliaryExpressionData n m s) :
    LocalSlot n m c → Poly (OriginalSource n (n + c))
  | .originalBoolean i => X (Sum.inr (booleanSlotIndex i))
  | .auxiliaryBoolean j => extendBooleanRepair (auxiliaryBooleanSlotSourceRepair Q j)
  | .definition clause => extendBooleanRepair (expandedClauseSourceRepair Q clause)
  | .replacement clause j => extendBooleanRepair (expandedClauseSourceRepair Q clause) +
      X (Sum.inr (clauseSlotIndex j))

theorem concreteSlotRepair_zero {n m c s : ℕ}
    (Q : AuxiliaryExpressionData n m s) (slot : LocalSlot n m c) :
    aeval originalZeroMap (concreteSlotRepair Q slot) = 0 := by
  cases slot with
  | originalBoolean i => simp [concreteSlotRepair, originalZeroMap]
  | auxiliaryBoolean j =>
      simpa [concreteSlotRepair, extendBooleanRepair_zero] using
        auxiliary_boolean_slot_source_repair_zero Q j
  | definition clause =>
      simpa [concreteSlotRepair, extendBooleanRepair_zero] using
        expanded_clause_source_repair_zero Q clause
  | replacement clause j =>
      change aeval originalZeroMap
        (extendBooleanRepair (expandedClauseSourceRepair Q clause) +
          X (Sum.inr (clauseSlotIndex j))) = 0
      rw [map_add, extendBooleanRepair_zero, expanded_clause_source_repair_zero]
      simp [originalZeroMap]

private theorem charTwo_add_self {α : Type*} (p : Poly α) : p + p = 0 := by
  have htwo : (2 : K) = 0 := by decide
  calc
    p + p = (2 : Poly α) * p := by ring
    _ = 0 := by
      change MvPolynomial.C (2 : K) * p = 0
      rw [htwo]
      simp

/-- The supplied slot repair specializes to the actual extended generator. -/
theorem concreteSlotRepair_filled {n m c q s w : ℕ}
    (Q : AuxiliaryExpressionData n m s) (old : Fin c → List (Literal n))
    (slot : Fin q → LocalSlot n m c) (hvalid : ValidLocalSlots Q old w slot) (j : Fin q) :
    aeval (originalFilledMap (cnfOriginalGenerators old)) (concreteSlotRepair Q (slot j)) =
      aeval (specializeVariables (sqfAuxiliaryPolynomial Q)) (extendedSlotGenerator (slot j)) := by
  cases hj : slot j with
  | originalBoolean i =>
      simp [concreteSlotRepair, originalFilledMap, cnfOriginalGenerators, booleanSlotIndex,
        extendedSlotGenerator, specializeVariables, BooleanLift.booleanGenerator]
  | auxiliaryBoolean i =>
      rw [concreteSlotRepair, extendBooleanRepair_filled,
        explicit_auxiliary_boolean_slot_source_identity]
      simp [extendedSlotGenerator, specializeVariables]
  | definition clause =>
      rw [concreteSlotRepair, extendBooleanRepair_filled,
        definition_clause_source_slot_identity Q clause (hvalid.definitionSound j clause hj)]
      exact (rawClausePolynomial_specialize Q clause).symm
  | replacement clause k =>
      have heq := replacement_clause_local_replacement_eq_original Q clause (old k)
        (hvalid.originalNodup k) (hvalid.replacementSound j clause k hj)
      rw [concreteSlotRepair, map_add, extendBooleanRepair_filled,
        expanded_clause_source_repair_boolean, heq]
      simp only [originalFilledMap, cnfOriginalGenerators, clauseSlotIndex,
        extendedSlotGenerator, rawClausePolynomial_specialize, aeval_X,
        Sum.elim_inr, Equiv.symm_apply_apply]
      rw [add_assoc, charTwo_add_self, add_zero]

theorem extendBooleanRepair_degree {n c : ℕ} (p : Poly (Sum (Fin n) (Fin n))) :
    (extendBooleanRepair (c := c) p).totalDegree ≤ p.totalDegree :=
  MvPolynomial.totalDegree_rename_le _ p

theorem concreteSlotRepair_degree {n m c q s w : ℕ}
    (Q : AuxiliaryExpressionData n m s) (old : Fin c → List (Literal n))
    (slot : Fin q → LocalSlot n m c) (hvalid : ValidLocalSlots Q old w slot) (j : Fin q) :
    (concreteSlotRepair Q (slot j)).totalDegree ≤ cnfPullbackDegreeFactor n w := by
  have hH := one_le_cnfPullbackDegreeFactor n w
  have hbounds := cnfPullbackDegreeFactor_bounds n w
  cases hj : slot j with
  | originalBoolean i =>
      simpa [concreteSlotRepair] using hH
  | auxiliaryBoolean i =>
      have hlocal := auxiliary_boolean_slot_source_repair_totalDegree_le Q i
      have hren := extendBooleanRepair_degree (c := c) (auxiliaryBooleanSlotSourceRepair Q i)
      change (extendBooleanRepair (auxiliaryBooleanSlotSourceRepair Q i)).totalDegree ≤ _
      omega
  | definition clause =>
      have hord := hvalid.clauseNodup j clause (Or.inl hj)
      have hwidth := hvalid.width j clause (Or.inl hj)
      have hlocal := expanded_clause_source_repair_totalDegree_le Q clause hord hwidth
      have hren := extendBooleanRepair_degree (c := c) (expandedClauseSourceRepair Q clause)
      change (extendBooleanRepair (expandedClauseSourceRepair Q clause)).totalDegree ≤ _
      omega
  | replacement clause i =>
      have hcase : slot j = .definition clause ∨
          ∃ k, slot j = .replacement clause k := Or.inr ⟨i, hj⟩
      have hord := hvalid.clauseNodup j clause hcase
      have hwidth := hvalid.width j clause hcase
      have hlocal := expanded_clause_source_repair_totalDegree_le Q clause hord hwidth
      have hren := extendBooleanRepair_degree (c := c) (expandedClauseSourceRepair Q clause)
      change (extendBooleanRepair (expandedClauseSourceRepair Q clause) +
        X (Sum.inr (clauseSlotIndex i))).totalDegree ≤ _
      calc
        _ ≤ max (extendBooleanRepair (c := c) (expandedClauseSourceRepair Q clause)).totalDegree
              (X (Sum.inr (clauseSlotIndex i)) : Poly (OriginalSource n (n + c))).totalDegree :=
          MvPolynomial.totalDegree_add _ _
        _ ≤ _ := by
          apply max_le
          · omega
          · simpa using hH

/-- The explicit definition-, replacement-, and Boolean-slot repairs give an
entire certificate pullback with the stated ordinary source-degree multiplier.
This theorem does not yet give a circuit-size bound for the whole pullback. -/
theorem concrete_cnf_global_pullback {n m c q s w : ℕ}
    (Q : AuxiliaryExpressionData n m s) (old : Fin c → List (Literal n))
    (slot : Fin q → LocalSlot n m c) (hvalid : ValidLocalSlots Q old w slot)
    (proof : Poly (ExtendedSource n m q)) (D : ℕ)
    (hproof : proof.totalDegree ≤ D)
    (hzero : aeval extendedZeroMap proof = 0)
    (hfilled : aeval (extendedFilledMap (fun j => extendedSlotGenerator (slot j))) proof = 1) :
    let result := pulledCertificate (sqfAuxiliaryPolynomial Q)
      (fun j => concreteSlotRepair Q (slot j)) proof
    aeval originalZeroMap result = 0 ∧
    aeval (originalFilledMap (cnfOriginalGenerators old)) result = 1 ∧
    result.totalDegree ≤ D * cnfPullbackDegreeFactor n w := by
  let aux := sqfAuxiliaryPolynomial Q
  let slots := fun j => concreteSlotRepair Q (slot j)
  have identities := global_pullback_identities (cnfOriginalGenerators old)
    (fun j => extendedSlotGenerator (slot j)) aux slots proof hzero hfilled
    (fun j => concreteSlotRepair_zero Q (slot j))
    (fun j => concreteSlotRepair_filled Q old slot hvalid j)
  refine ⟨identities.1, identities.2, ?_⟩
  apply arbitrary_source_substitution_degree proof (pullbackVariables aux slots)
    D (cnfPullbackDegreeFactor n w) (one_le_cnfPullbackDegreeFactor n w) hproof
  intro z
  cases z with
  | inl v =>
      cases v with
      | inl i =>
          simpa [pullbackVariables] using one_le_cnfPullbackDegreeFactor n w
      | inr j =>
          have haux := cnfPullbackAuxiliarySourceImage_totalDegree_le Q j
          let lifting : Sum (Fin n) (Fin n) → OriginalSource n (n + c) :=
            Sum.elim (fun i => Sum.inl i)
              (fun i => Sum.inr (booleanSlotIndex (c := c) i))
          have heq : cnfPullbackAuxiliarySourceImage Q j =
              rename (Sum.inl : Fin n → Sum (Fin n) (Fin n)) (aux j) := by
            simp [cnfPullbackAuxiliarySourceImage, MvPolynomial.rename_eq_aeval,
              Function.comp_def, aux]
          have hren := MvPolynomial.totalDegree_rename_le lifting
            (cnfPullbackAuxiliarySourceImage Q j)
          rw [heq] at haux
          rw [heq, MvPolynomial.rename_rename] at hren
          change (rename (Sum.inl : Fin n → OriginalSource n (n + c)) (aux j)).totalDegree ≤ _
          have hmap : lifting ∘ (Sum.inl : Fin n → Sum (Fin n) (Fin n)) =
              (Sum.inl : Fin n → OriginalSource n (n + c)) := by
            funext i
            rfl
          rw [hmap] at hren
          have hbound := (cnfPullbackDegreeFactor_bounds n w).1
          have hwidth : n ≤ (w + 1) * n := by nlinarith
          omega
  | inr j =>
      exact concreteSlotRepair_degree Q old slot hvalid j

end
end P06CNFPullback

namespace P06CNFPullback

noncomputable section
open MvPolynomial P06TwoTreeCircuit

/-- Evaluating the formal polynomial at each circuit node commutes with
running the same actual ordered program in any commutative K-algebra. -/
theorem orderedProgram_polynomial_aeval {σ τ : Type} {N : ℕ}
    (p : OrderedProgram σ K N) (ρ : σ → Poly τ) (j : Fin N) :
    OrderedProgram.run p C ρ j = aeval ρ (OrderedProgram.run p C X j) := by
  induction p with
  | nil => exact Fin.elim0 j
  | snoc previous op ih =>
      induction j using Fin.lastCases with
      | cast i => simpa only [OrderedProgram.run, Fin.lastCases_castSucc] using ih i
      | last =>
          cases op <;>
            simp [OrderedProgram.run, ih, MvPolynomial.aeval_X]

theorem pullbackSharedDAG_eval {σ τ : Type} [Fintype σ]
    (images : σ → FiniteDAG τ K) (source : FiniteDAG σ K) :
    (pullbackSharedDAG images source).eval C X =
      aeval (fun z => (images z).eval C X) (source.eval C X) := by
  let bank := finiteReplacementBank images
  change OrderedProgram.run
      (OrderedProgram.substituteProgram bank.nodes
        (fun z => bank.output (Fintype.equivFin σ z)) source.nodes) C X
        (Fin.natAdd bank.size source.output) = _
  rw [OrderedProgram.run_substitute]
  have hb : (fun z => OrderedProgram.run bank.nodes C X
      (bank.output (Fintype.equivFin σ z))) = fun z => (images z).eval C X := by
    funext z
    simpa [bank, finiteReplacementBank] using
      (packFamily_eval (Fintype.card σ)
        (fun i => images ((Fintype.equivFin σ).symm i)) C X (Fintype.equivFin σ z))
  rw [hb]
  exact orderedProgram_polynomial_aeval source.nodes (fun z => (images z).eval C X) source.output

theorem pullbackSharedDAG_size {σ τ : Type} [Fintype σ]
    (images : σ → FiniteDAG τ K) (source : FiniteDAG σ K) :
    (pullbackSharedDAG images source).size = source.size +
      familyNodeCount (Fintype.card σ)
        (fun i => images ((Fintype.equivFin σ).symm i)) := by
  simp [pullbackSharedDAG, finiteReplacementBank, packFamily_size, Nat.add_comm]

/-- The actual shared circuit computes the concrete pulled certificate and
charges its source DAG and every explicit replacement DAG once. -/
theorem cnf_pullback_shared_circuit {n m c q s w : ℕ}
    (Q : AuxiliaryExpressionData n m s) (old : Fin c → List (Literal n))
    (slot : Fin q → LocalSlot n m c) (hvalid : ValidLocalSlots Q old w slot)
    (source : FiniteDAG (ExtendedSource n m q) K)
    (images : ExtendedSource n m q → FiniteDAG (OriginalSource n (n + c)) K)
    (himages : ∀ z, (images z).eval C X =
      pullbackVariables (sqfAuxiliaryPolynomial Q) (fun j => concreteSlotRepair Q (slot j)) z)
    (D : ℕ) (hdegree : (source.eval C X).totalDegree ≤ D)
    (hzero : aeval extendedZeroMap (source.eval C X) = 0)
    (hfilled : aeval (extendedFilledMap (fun j => extendedSlotGenerator (slot j)))
      (source.eval C X) = 1) :
    let result := (pullbackSharedDAG images source).eval C X
    aeval originalZeroMap result = 0 ∧
    aeval (originalFilledMap (cnfOriginalGenerators old)) result = 1 ∧
    result.totalDegree ≤ D * cnfPullbackDegreeFactor n w ∧
    (pullbackSharedDAG images source).size = source.size +
      familyNodeCount (Fintype.card (ExtendedSource n m q))
        (fun i => images ((Fintype.equivFin (ExtendedSource n m q)).symm i)) := by
  have heval : (pullbackSharedDAG images source).eval C X =
      pulledCertificate (sqfAuxiliaryPolynomial Q)
        (fun j => concreteSlotRepair Q (slot j)) (source.eval C X) := by
    have himagesFun : (fun z => (images z).eval C X) =
        pullbackVariables (sqfAuxiliaryPolynomial Q)
          (fun j => concreteSlotRepair Q (slot j)) := funext himages
    rw [pullbackSharedDAG_eval, himagesFun]
    rfl
  rw [heval]
  have h := concrete_cnf_global_pullback Q old slot hvalid
    (source.eval C X) D hdegree hzero hfilled
  exact ⟨h.1, h.2.1, h.2.2, pullbackSharedDAG_size images source⟩

end
end P06CNFPullback

namespace P06CNFPullback

noncomputable section
open MvPolynomial P06TwoTreeCircuit

theorem AtomicLocalCircuit.toDAG_eval {α : Type} {p : LocalFactorCircuit α}
    (h : AtomicLocalCircuit p) : h.toDAG.eval C X = p.eval := by
  induction h with
  | zero =>
      change OrderedProgram.run (.snoc .nil (.constant 0)) C X (Fin.last 0) = 0
      rw [OrderedProgram.run]
      dsimp only
      rw [Fin.lastCases_last]
      simp
  | one =>
      change OrderedProgram.run (.snoc .nil (.constant 1)) C X (Fin.last 0) = 1
      rw [OrderedProgram.run]
      dsimp only
      rw [Fin.lastCases_last]
      simp
  | var i =>
      change OrderedProgram.run (.snoc .nil (.input i)) C X (Fin.last 0) = X i
      rw [OrderedProgram.run]
      dsimp only
      rw [Fin.lastCases_last]
  | add hp hq ihp ihq =>
      simp only [toDAG, FiniteDAG.eval, FiniteDAG.evalAt, OrderedProgram.run,
        Fin.lastCases_last, OrderedProgram.run_append_prefix, OrderedProgram.run_append,
        LocalFactorCircuit.eval]
      change hp.toDAG.eval C X + hq.toDAG.eval C X = _
      rw [ihp, ihq]
  | mul hp hq ihp ihq =>
      simp only [toDAG, FiniteDAG.eval, FiniteDAG.evalAt, OrderedProgram.run,
        Fin.lastCases_last, OrderedProgram.run_append_prefix, OrderedProgram.run_append,
        LocalFactorCircuit.eval]
      change hp.toDAG.eval C X * hq.toDAG.eval C X = _
      rw [ihp, ihq]

theorem AtomicLocalCircuit.toDAG_size {α : Type} {p : LocalFactorCircuit α}
    (h : AtomicLocalCircuit p) : h.toDAG.size = p.nodeCount := by
  induction h with
  | zero | one | var => rfl
  | add hp hq ihp ihq => simp [toDAG, LocalFactorCircuit.nodeCount, ihp, ihq]; omega
  | mul hp hq ihp ihq => simp [toDAG, LocalFactorCircuit.nodeCount, ihp, ihq]; omega

end
end P06CNFPullback

namespace P06CNFPullback
noncomputable section
open MvPolynomial P06TwoTreeCircuit

def termCoordinateData {n : ℕ} (term : List (Literal n)) (i : Fin n) :
    TaggedCoordinateFactorData n :=
  ⟨i, coordinateFactorDataAt i (positiveLiteralCount term i) (negativeLiteralCount term i)⟩

theorem explicitTermReduction_eval {n : ℕ} (term : List (Literal n))
    (indices : List (Fin n)) :
    (explicitTermReduction term indices).eval =
      aeval (fun i : Fin n => (X (Sum.inl i) : Poly (Sum (Fin n) (Fin n))))
        (taggedReductionProduct (indices.map (termCoordinateData term))) := by
  induction indices with
  | nil => simp [explicitTermReduction, LocalFactorCircuit.eval, taggedReductionProduct, reductionProduct]
  | cons i rest ih =>
      simp [explicitTermReduction, LocalFactorCircuit.eval, termReductionGate,
        LocalFactorCircuit.mapInputs_eval, coordinateReductionCircuitAt_eval,
        termCoordinateData, taggedReductionProduct, reductionProduct, ih,
        MvPolynomial.rename_eq_aeval, Function.comp_def]

theorem explicitTermRepair_eval {n : ℕ} (term : List (Literal n))
    (indices : List (Fin n)) :
    (explicitTermRepair term indices).eval =
      taggedSourceRepair (indices.map (termCoordinateData term)) := by
  induction indices with
  | nil => simp [explicitTermRepair, LocalFactorCircuit.eval, taggedSourceRepair]
  | cons i rest ih =>
      simp [explicitTermRepair, LocalFactorCircuit.eval, termFactorGate, termQuotientGate,
        LocalFactorCircuit.mapInputs_eval, coordinateFactorCircuitAt_eval,
        coordinateQuotientCircuitAt_eval, explicitTermReduction_eval, termCoordinateData,
        taggedSourceRepair, ih, MvPolynomial.rename_eq_aeval, Function.comp_def]

theorem groupedTermData_eq {n : ℕ} (term : List (Literal n)) :
    groupedTermFactorData term = Finset.univ.toList.map (termCoordinateData term) := by
  rfl

theorem term_literal_counts_le {n : ℕ} (term : List (Literal n)) (i : Fin n) :
    positiveLiteralCount term i ≤ term.length ∧
      negativeLiteralCount term i ≤ term.length := by
  exact ⟨List.length_filter_le _ _, List.length_filter_le _ _⟩

theorem termFactorGate_size_le {n : ℕ} (term : List (Literal n)) (i : Fin n) :
    (termFactorGate term i).nodeCount ≤ 3 + 6 * term.length := by
  have h := term_literal_counts_le term i
  simp only [termFactorGate, LocalFactorCircuit.mapInputs_nodeCount,
    coordinateFactorCircuitAt_nodeCount]
  omega

theorem termReductionGate_size_le {n : ℕ} (term : List (Literal n)) (i : Fin n) :
    (termReductionGate term i).nodeCount ≤ 5 := by
  simp only [termReductionGate, LocalFactorCircuit.mapInputs_nodeCount]
  exact coordinateReductionCircuitAt_nodeCount_le _ _ _

theorem termQuotientGate_size_le {n : ℕ} (term : List (Literal n)) (i : Fin n) :
    (termQuotientGate term i).nodeCount ≤ 1 + 4 * term.length + 16 * term.length ^ 2 := by
  have hc := term_literal_counts_le term i
  have hsum : positiveLiteralCount term i + negativeLiteralCount term i ≤ 2 * term.length := by omega
  have hp := Nat.pow_le_pow_left hsum 2
  have hq := coordinateQuotientCircuitAt_nodeCount_le i
    (positiveLiteralCount term i) (negativeLiteralCount term i)
  simp only [termQuotientGate, LocalFactorCircuit.mapInputs_nodeCount]
  nlinarith

theorem explicitTermReduction_size_le {n : ℕ} (term : List (Literal n))
    (indices : List (Fin n)) :
    (explicitTermReduction term indices).nodeCount ≤ 1 + 6 * indices.length := by
  induction indices with
  | nil => simp [explicitTermReduction, LocalFactorCircuit.nodeCount]
  | cons i rest ih =>
      have h := termReductionGate_size_le term i
      simp only [explicitTermReduction, LocalFactorCircuit.nodeCount, List.length_cons]
      omega

theorem explicitTermRepair_size_le {n : ℕ} (term : List (Literal n))
    (indices : List (Fin n)) (N : ℕ) (hlen : indices.length ≤ N) :
    (explicitTermRepair term indices).nodeCount ≤
      1 + indices.length * termRepairGateBudget N term.length := by
  induction indices with
  | nil => simp [explicitTermRepair, LocalFactorCircuit.nodeCount]
  | cons i rest ih =>
      have hrest : rest.length ≤ N := by simp only [List.length_cons] at hlen; omega
      have ht := ih hrest
      have hf := termFactorGate_size_le term i
      have hq := termQuotientGate_size_le term i
      have hr := explicitTermReduction_size_le term rest
      simp only [explicitTermRepair, LocalFactorCircuit.nodeCount, List.length_cons,
        Nat.succ_mul, termRepairGateBudget] at *
      omega

theorem explicitRepairSum_eval {n : ℕ} (terms : List (List (Literal n))) :
    (explicitRepairSum terms).eval =
      (terms.map fun term => taggedSourceRepair (groupedTermFactorData term)).sum := by
  induction terms with
  | nil => simp [explicitRepairSum, LocalFactorCircuit.eval]
  | cons term rest ih =>
      simp [explicitRepairSum, LocalFactorCircuit.eval, explicitTermRepair_eval,
        ← groupedTermData_eq, ih]

theorem termRepairGateBudget_mono (n : ℕ) {a b : ℕ} (h : a ≤ b) :
    termRepairGateBudget n a ≤ termRepairGateBudget n b := by
  unfold termRepairGateBudget
  have hp := Nat.pow_le_pow_left h 2
  omega

theorem explicitRepairSum_size_le {n : ℕ} (terms : List (List (Literal n)))
    (L : ℕ) (hL : ∀ term ∈ terms, term.length ≤ L) :
    (explicitRepairSum terms).nodeCount ≤
      1 + terms.length * (2 + n * termRepairGateBudget n L) := by
  induction terms with
  | nil => simp [explicitRepairSum, LocalFactorCircuit.nodeCount]
  | cons term rest ih =>
      have hhead : term.length ≤ L := hL term (by simp)
      have htail : ∀ t ∈ rest, t.length ≤ L := by
        intro t ht
        exact hL t (by simp [ht])
      have hp := explicitTermRepair_size_le term (Finset.univ : Finset (Fin n)).toList n
        (by simp)
      have hm := Nat.mul_le_mul_left n (termRepairGateBudget_mono n hhead)
      have ht := ih htail
      simp only [List.length_cons, Finset.length_toList, Finset.card_univ,
        Fintype.card_fin] at hp
      simp only [explicitRepairSum, LocalFactorCircuit.nodeCount, List.length_cons, Nat.succ_mul]
      omega

end
end P06CNFPullback

namespace P06CNFPullback
noncomputable section
open MvPolynomial P06TwoTreeCircuit

theorem explicitLiteralGate_eval {n : ℕ} (lit : Literal n) :
    (explicitLiteralGate lit).eval = literalFactor (fun i => X i) lit := by
  cases lit with
  | mk i b => cases b <;> simp [explicitLiteralGate, LocalFactorCircuit.eval, literalFactor]

theorem explicitProductGate_eval {n : ℕ} (term : List (Literal n)) :
    (explicitProductGate term).eval = literalProduct (fun i => X i) term := by
  induction term with
  | nil => simp [explicitProductGate, LocalFactorCircuit.eval, literalProduct]
  | cons lit rest ih => simp [explicitProductGate, LocalFactorCircuit.eval,
      literalProduct, explicitLiteralGate_eval, ih]

theorem explicitAuxiliaryGate_eval {n : ℕ} (terms : List (List (Literal n))) :
    (explicitAuxiliaryGate terms).eval = xorProductSum terms := by
  induction terms with
  | nil => simp [explicitAuxiliaryGate, LocalFactorCircuit.eval, xorProductSum]
  | cons term rest ih => simp [explicitAuxiliaryGate, LocalFactorCircuit.eval,
      xorProductSum, explicitProductGate_eval, ih]

theorem explicitSlotSumGate_eval {n c : ℕ} (terms : List (List (Literal n))) :
    (explicitSlotSumGate (c := c) terms).eval =
      extendBooleanRepair ((terms.map fun term =>
        taggedSourceRepair (groupedTermFactorData term)).sum) := by
  simp [explicitSlotSumGate, LocalFactorCircuit.mapInputs_eval, explicitRepairSum_eval,
    extendBooleanRepair, repairVariableRename]

theorem concreteSlotGate_eval {n m c s : ℕ} (Q : AuxiliaryExpressionData n m s)
    (slot : LocalSlot n m c) : (concreteSlotGate Q slot).eval = concreteSlotRepair Q slot := by
  cases slot with
  | originalBoolean i => rfl
  | auxiliaryBoolean j => simp [concreteSlotGate, concreteSlotRepair, explicitSlotSumGate_eval,
      auxiliaryBooleanSlotSourceRepair]
  | definition clause => simp [concreteSlotGate, concreteSlotRepair, explicitSlotSumGate_eval,
      expandedClauseSourceRepair]
  | replacement clause j => simp [concreteSlotGate, concreteSlotRepair, LocalFactorCircuit.eval,
      explicitSlotSumGate_eval, expandedClauseSourceRepair]

theorem constructedInputDAG_eval {n m c q s : ℕ} (Q : AuxiliaryExpressionData n m s)
    (slot : Fin q → LocalSlot n m c) (z : ExtendedSource n m q) :
    (constructedInputDAG Q slot z).eval C X =
      pullbackVariables (sqfAuxiliaryPolynomial Q) (fun j => concreteSlotRepair Q (slot j)) z := by
  rw [constructedInputDAG, AtomicLocalCircuit.toDAG_eval]
  cases z with
  | inl x =>
      cases x with
      | inl i => rfl
      | inr j =>
          simp [pullbackInputGate, LocalFactorCircuit.mapInputs_eval, explicitAuxiliaryGate_eval,
            pullbackVariables, sqfAuxiliaryPolynomial, auxiliaryPolynomial,
            AuxiliaryExpressionData.toLegacy]
  | inr j => exact concreteSlotGate_eval Q (slot j)

theorem constructed_cnf_pullback {n m c q s w : ℕ}
    (Q : AuxiliaryExpressionData n m s) (old : Fin c → List (Literal n))
    (slot : Fin q → LocalSlot n m c) (hvalid : ValidLocalSlots Q old w slot)
    (source : FiniteDAG (ExtendedSource n m q) K) (D : ℕ)
    (hdegree : (source.eval C X).totalDegree ≤ D)
    (hzero : aeval extendedZeroMap (source.eval C X) = 0)
    (hfilled : aeval (extendedFilledMap (fun j => extendedSlotGenerator (slot j)))
      (source.eval C X) = 1) :
    let result := (constructedPullbackDAG Q slot source).eval C X
    aeval originalZeroMap result = 0 ∧
    aeval (originalFilledMap (cnfOriginalGenerators old)) result = 1 ∧
    result.totalDegree ≤ D * cnfPullbackDegreeFactor n w ∧
    (constructedPullbackDAG Q slot source).size = source.size +
      familyNodeCount (Fintype.card (ExtendedSource n m q))
        (fun i => constructedInputDAG Q slot
          ((Fintype.equivFin (ExtendedSource n m q)).symm i)) := by
  exact cnf_pullback_shared_circuit Q old slot hvalid source (constructedInputDAG Q slot)
    (constructedInputDAG_eval Q slot) D hdegree hzero hfilled

end
end P06CNFPullback

namespace P06CNFPullback

variable {n m s w : ℕ} (Q : AuxiliaryExpressionData n m s)

private theorem fin_list_length (xs : List (Fin n)) (h : xs.Nodup) : xs.length ≤ n := by
  simpa [List.toFinset_card_of_nodup h] using Finset.card_le_univ xs.toFinset

/-- Square-freeness counts underlying variables, independently of their signs. -/
theorem auxiliaryTerm_length_le (j : Fin m) (term : List (Literal n))
    (hterm : term ∈ Q.terms j) : term.length ≤ n := by
  simpa using fin_list_length _ (Q.squareFreeByVariable j term hterm)

private theorem expansion_part_length (lit : Sum (Fin n) (Fin m) × Bool)
    (part : List (Literal n)) (hp : part ∈ literalExpansionLiteralTerms Q lit) :
    part.length ≤ literalExpansionLengthAllowance lit := by
  cases ha : lit.1 with
  | inl i =>
    simp [literalExpansionLiteralTerms, ha] at hp
    simp [hp, literalExpansionLengthAllowance, ha]
  | inr j =>
    simp only [literalExpansionLengthAllowance, ha]
    cases hb : lit.2 <;> simp [literalExpansionLiteralTerms, ha, hb] at hp
    · exact auxiliaryTerm_length_le Q j part hp
    · rcases hp with rfl | hp
      · simp
      · exact auxiliaryTerm_length_le Q j part hp

/-- An ordinary literal contributes one position; each auxiliary choice
contributes at most one position per underlying variable. -/
theorem expandedClauseLiteralTerm_length_le (clause : List (Sum (Fin n) (Fin m) × Bool))
    (term : List (Literal n)) (ht : term ∈ expandedClauseLiteralTerms Q clause) :
    term.length ≤ (ordinaryClauseVariables clause).length + n * auxiliaryWidth Q clause := by
  induction clause generalizing term with
  | nil =>
    simp [expandedClauseLiteralTerms, cartesianLiteralTerms] at ht
    simp [ht]
  | cons lit rest ih =>
    simp only [expandedClauseLiteralTerms, List.map_cons, cartesianLiteralTerms] at ht
    obtain ⟨head, hh, hm⟩ := List.mem_flatMap.mp ht
    obtain ⟨tail, ht', rfl⟩ := List.mem_map.mp hm
    rw [List.length_append]
    apply (Nat.add_le_add (expansion_part_length Q lit head hh) (ih tail ht')).trans
    cases ha : lit.1 <;>
      simp [literalExpansionLengthAllowance, ordinaryClauseVariables, auxiliaryWidth,
        auxiliaryExpansionChoices, ha, Nat.mul_add] <;> omega

theorem expandedClauseLiteralTerm_length_bound (clause : List (Sum (Fin n) (Fin m) × Bool))
    (hnodup : (ordinaryClauseVariables clause).Nodup) (hwidth : auxiliaryWidth Q clause ≤ w)
    (term : List (Literal n)) (ht : term ∈ expandedClauseLiteralTerms Q clause) :
    term.length ≤ (w + 1) * n := by
  calc
    _ ≤ _ := expandedClauseLiteralTerm_length_le Q clause term ht
    _ ≤ n + n * w := Nat.add_le_add (fin_list_length _ hnodup) (Nat.mul_le_mul_left n hwidth)
    _ = _ := by ring

theorem auxiliaryBooleanSlotTerm_length_le (j : Fin m) (term : List (Literal n))
    (ht : term ∈ auxiliaryBooleanSlotLiteralTerms Q j) : term.length ≤ 2 * n := by
  rw [two_mul]
  rcases List.mem_append.mp ht with hp | hs
  · obtain ⟨left, hl, hm⟩ := List.mem_flatMap.mp hp
    obtain ⟨right, hr, rfl⟩ := List.mem_map.mp hm
    rw [List.length_append]
    exact Nat.add_le_add (auxiliaryTerm_length_le Q j left hl) (auxiliaryTerm_length_le Q j right hr)
  · exact (auxiliaryTerm_length_le Q j term hs).trans (Nat.le_add_right _ _)

end P06CNFPullback

namespace P06CNFPullback

open MvPolynomial P06TwoTreeCircuit

variable {n m c q s w : ℕ}

private theorem productGate_size (term : List (Literal n)) :
    (explicitProductGate term).nodeCount ≤ 1 + 4 * term.length := by
  induction term with
  | nil => simp [explicitProductGate, LocalFactorCircuit.nodeCount]
  | cons lit rest ih =>
    cases hb : lit.2 <;>
      simp [explicitProductGate, explicitLiteralGate, hb, LocalFactorCircuit.nodeCount] <;> omega

private theorem auxiliaryGate_size (terms : List (List (Literal n)))
    (h : ∀ t ∈ terms, t.length ≤ n) :
    (explicitAuxiliaryGate terms).nodeCount ≤ 1 + terms.length * (2 + 4 * n) := by
  induction terms with
  | nil => simp [explicitAuxiliaryGate, LocalFactorCircuit.nodeCount]
  | cons t ts ih =>
    have hh := h t List.mem_cons_self
    have hp := productGate_size t
    have hr := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    rw [explicitAuxiliaryGate, LocalFactorCircuit.nodeCount, List.length_cons, Nat.succ_mul]
    omega

private theorem slotSum_size (terms : List (List (Literal n))) (count L : ℕ)
    (hcount : terms.length ≤ count) (hlen : ∀ t ∈ terms, t.length ≤ L) :
    (explicitSlotSumGate (c := c) terms).nodeCount ≤
      1 + count * (2 + n * termRepairGateBudget n L) := by
  rw [explicitSlotSumGate, LocalFactorCircuit.mapInputs_nodeCount]
  exact (explicitRepairSum_size_le terms L hlen).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcount) _)

variable (Q : AuxiliaryExpressionData n m s) (old : Fin c → List (Literal n))
  (slot : Fin q → LocalSlot n m c) (hvalid : ValidLocalSlots Q old w slot)

include hvalid

private theorem concreteSlotGate_size_le (j : Fin q) :
    (concreteSlotGate Q (slot j)).nodeCount ≤ pullbackInputGateBudget n s w := by
  have clauseBound (clause : List (Sum (Fin n) (Fin m) × Bool))
      (hj : slot j = .definition clause ∨ ∃ k, slot j = .replacement clause k) :
      (explicitSlotSumGate (c := c) (expandedClauseLiteralTerms Q clause)).nodeCount ≤
        1 + (s + 1) ^ w * (2 + n * termRepairGateBudget n ((w + 1) * n)) := by
    have hw := hvalid.width j clause hj
    apply slotSum_size _ _ _ _ (expandedClauseLiteralTerm_length_bound Q clause
      (hvalid.clauseNodup j clause hj) hw)
    rw [expandedClauseLiteralTerms_length_eq_count]
    exact clause_expansion_term_count_bound Q clause hw
  unfold pullbackInputGateBudget
  cases hs : slot j with
  | originalBoolean i =>
    rw [concreteSlotGate, LocalFactorCircuit.nodeCount]
    omega
  | auxiliaryBoolean i =>
    have h := slotSum_size (c := c) _ _ _ (auxiliaryBooleanSlotLiteralTerms_length_le Q i)
      (auxiliaryBooleanSlotTerm_length_le Q i)
    rw [concreteSlotGate]
    omega
  | definition clause =>
    have h := clauseBound clause (.inl hs)
    rw [concreteSlotGate]
    omega
  | replacement clause k =>
    have h := clauseBound clause (.inr ⟨k, hs⟩)
    simp only [concreteSlotGate, LocalFactorCircuit.nodeCount]
    omega

/-- The exact DAG generated by the atomic compiler is charged, including
all coordinate factors, reductions, quotients and the old clause input. -/
theorem constructedInputDAG_size_le (z : ExtendedSource n m q) :
    (constructedInputDAG Q slot z).size ≤ pullbackInputGateBudget n s w := by
  rw [constructedInputDAG, AtomicLocalCircuit.toDAG_size]
  rcases z with (i | j) | k
  · rw [pullbackInputGate, LocalFactorCircuit.nodeCount]
    unfold pullbackInputGateBudget
    omega
  · rw [pullbackInputGate, LocalFactorCircuit.mapInputs_nodeCount]
    have h := auxiliaryGate_size (Q.terms j) (auxiliaryTerm_length_le Q j)
    have hb := Nat.mul_le_mul_right (2 + 4 * n) (Q.termBound j)
    unfold pullbackInputGateBudget
    omega
  · exact concreteSlotGate_size_le Q old slot hvalid k

omit hvalid in
private theorem family_size_le {τ : Type} {k B : ℕ} (family : Fin k → FiniteDAG τ K)
    (h : ∀ i, (family i).size ≤ B) : familyNodeCount k family ≤ k * B := by
  induction k with
  | zero => simp [familyNodeCount]
  | succ k ih =>
    rw [familyNodeCount, Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i => family i.castSucc) (fun i => h i.castSucc)) (h _)

/-- The replacement bank is shared across all uses of an input in the source. -/
theorem constructedPullbackDAG_size_le (source : FiniteDAG (ExtendedSource n m q) K) :
    (constructedPullbackDAG Q slot source).size ≤
      source.size + (n + m + q) * pullbackInputGateBudget n s w := by
  rw [constructedPullbackDAG, pullbackSharedDAG_size]
  apply Nat.add_le_add_left
  have hcard : Fintype.card (ExtendedSource n m q) = n + m + q := by
    simp [ExtendedSource, ExtendedVariables]
  exact (family_size_le _ (fun i => constructedInputDAG_size_le Q old slot hvalid
    ((Fintype.equivFin (ExtendedSource n m q)).symm i))).trans_eq
      (congrArg (· * pullbackInputGateBudget n s w) hcard)

/-- The constructed shared atomic DAG satisfies both certificate identities,
the degree bound and the explicit gate bound simultaneously. -/
theorem constructed_cnf_pullback_size (source : FiniteDAG (ExtendedSource n m q) K) (D : ℕ)
    (hdegree : (source.eval C X).totalDegree ≤ D)
    (hzero : aeval extendedZeroMap (source.eval C X) = 0)
    (hfilled : aeval (extendedFilledMap (fun j => extendedSlotGenerator (slot j)))
      (source.eval C X) = 1) :
    let result := (constructedPullbackDAG Q slot source).eval C X
    aeval originalZeroMap result = 0 ∧
    aeval (originalFilledMap (cnfOriginalGenerators old)) result = 1 ∧
    result.totalDegree ≤ D * cnfPullbackDegreeFactor n w ∧
    (constructedPullbackDAG Q slot source).size ≤
      source.size + (n + m + q) * pullbackInputGateBudget n s w := by
  obtain ⟨hz, hf, hd, _⟩ := constructed_cnf_pullback Q old slot hvalid source D hdegree hzero hfilled
  exact ⟨hz, hf, hd, constructedPullbackDAG_size_le Q old slot hvalid source⟩

end P06CNFPullback

open P06CNFPullback P06TwoTreeCircuit MvPolynomial

theorem solution {n m c q s w : ℕ} (Q : AuxiliaryExpressionData n m s)
    (old : Fin c → List (Literal n)) (slot : Fin q → LocalSlot n m c)
    (hvalid : ValidLocalSlots Q old w slot) (source : FiniteDAG (ExtendedSource n m q) K) (D : ℕ)
    (hdegree : (source.eval C X).totalDegree ≤ D)
    (hzero : aeval extendedZeroMap (source.eval C X) = 0)
    (hfilled : aeval (extendedFilledMap (fun j => extendedSlotGenerator (slot j)))
      (source.eval C X) = 1) :
    let result := (constructedPullbackDAG Q slot source).eval C X
    aeval originalZeroMap result = 0 ∧
    aeval (originalFilledMap (cnfOriginalGenerators old)) result = 1 ∧
    result.totalDegree ≤ D * cnfPullbackDegreeFactor n w ∧
    (constructedPullbackDAG Q slot source).size ≤
      source.size + (n + m + q) * pullbackInputGateBudget n s w := by
  exact P06CNFPullback.constructed_cnf_pullback_size Q old slot hvalid source D hdegree hzero hfilled

#print axioms P06CNFPullback.constructed_cnf_pullback_size
#print axioms solution
