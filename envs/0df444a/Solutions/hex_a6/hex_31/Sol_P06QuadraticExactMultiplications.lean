-- Prove2me | solution 1 for P06QuadraticExactMultiplications
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-15T01:16:06.119705+00:00
-- url     : https://prove2.me/submissions/7e5c0876-6af8-4758-98a8-d6f6ed26adb9

import Definitions.hex_3f.hex_30.Def_P06QuadraticCost

namespace ChainCertificateSize
open scoped BigOperators
theorem value_sumCircuit {σ : Type*} (n : ℕ) (f : Fin n → Circuit σ) :
    value (sumCircuit n f) = ∑ i : Fin n, value (f i) := by
  induction n with
  | zero => simp [sumCircuit, value]
  | succ n ih => simp [sumCircuit, value, Fin.sum_univ_succ, ih]
end ChainCertificateSize

/-!
The degree-zero, degree-one, and degree-two projections of an ordinary
multivariate polynomial over `ZMod 2`.  This file establishes an algebraic
identity for ordinary polynomial multiplication only; it makes no claim about
arithmetic-circuit size or gate complexity.
-/

namespace QuadraticHomogeneous

noncomputable section

open MvPolynomial

variable {σ : Type*}

/-- The homogeneous part of total degree zero. -/
def π₀ (f : MvPolynomial σ (ZMod 2)) : MvPolynomial σ (ZMod 2) :=
  MvPolynomial.homogeneousComponent 0 f

/-- The homogeneous part of total degree one. -/
def π₁ (f : MvPolynomial σ (ZMod 2)) : MvPolynomial σ (ZMod 2) :=
  MvPolynomial.homogeneousComponent 1 f

/-- The homogeneous part of total degree two. -/
def π₂ (f : MvPolynomial σ (ZMod 2)) : MvPolynomial σ (ZMod 2) :=
  MvPolynomial.homogeneousComponent 2 f

/-- Degree-two projection is additive (and hence linear over `ZMod 2`). -/
theorem π₂_add (f g : MvPolynomial σ (ZMod 2)) :
    π₂ (f + g) = π₂ f + π₂ g := by
  exact map_add (MvPolynomial.homogeneousComponent 2) f g

/-- Ordinary multiplication contributes to degree two only from the
`0+2`, `1+1`, and `2+0` homogeneous products. -/
theorem π₂_mul (f g : MvPolynomial σ (ZMod 2)) :
    π₂ (f * g) = π₀ f * π₂ g + π₁ f * π₁ g + π₂ f * π₀ g := by
  classical
  let A := MvPolynomial.homogeneousSubmodule σ (ZMod 2)
  letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
  have h := DirectSum.coe_mul_apply_eq_sum_antidiagonal A
    (DirectSum.decompose A f) (DirectSum.decompose A g) 2
  rw [← DirectSum.decompose_mul] at h
  have hcomponent :
      MvPolynomial.homogeneousComponent 2 (f * g) =
        ∑ ij ∈ Finset.antidiagonal 2,
          MvPolynomial.homogeneousComponent ij.1 f *
            MvPolynomial.homogeneousComponent ij.2 g := by
    simpa only [← DirectSum.Decomposition.decompose'_eq,
      MvPolynomial.decomposition.decompose'_apply] using h
  have ha : (Finset.antidiagonal 2 : Finset (ℕ × ℕ)) = {(0, 2), (1, 1), (2, 0)} := by
    decide
  simpa [ha, π₀, π₁, π₂, add_assoc] using hcomponent

end

end QuadraticHomogeneous


/-!
For an explicit acyclic arithmetic-circuit trace over `F₂`, including shared
intermediate values, the degree-two part of every node belongs to the span of
one product of degree-one parts per multiplication gate. This is an ingredient
of the multiplication-gate lower bound, not the complete classification of
quadratic forms or a sharp gate-count theorem.
-/

namespace QuadraticCircuitTrace

open QuadraticHomogeneous

noncomputable section


/-- The bilinear degree-two contribution created by one multiplication gate. -/
def seed {σ : Type*} (gates : ℕ → Gate σ) (values : ℕ → Poly σ) (i : ℕ) : Poly σ :=
  match gates i with
  | .multiply j k => π₁ (values j) * π₁ (values k)
  | _ => 0

/-- Even with arbitrary sharing and cancellation, no additional quadratic
seed arises except one per multiplication gate. -/
theorem degree_two_in_seed_span {σ : Type*} (n : ℕ) (gates : ℕ → Gate σ)
    (values : ℕ → Poly σ) (hvalid : Valid n gates values) :
    ∀ i, i < n → π₂ (values i) ∈
      Submodule.span F (seed gates values '' (↑(multiplicationGates n gates) : Set ℕ)) := by
  classical
  let W : Submodule F (Poly σ) :=
    Submodule.span F (seed gates values '' (↑(multiplicationGates n gates) : Set ℕ))
  have hmain : ∀ i, i < n → π₂ (values i) ∈ W := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have hv := hvalid i hi
      cases hg : gates i with
      | constant c =>
          simp only [hg] at hv
          rw [hv]
          have hz : π₂ (MvPolynomial.C c : Poly σ) = 0 := by
            apply MvPolynomial.homogeneousComponent_eq_zero
            simp
          rw [hz]
          exact W.zero_mem
      | input x =>
          simp only [hg] at hv
          rw [hv]
          have hz : π₂ (MvPolynomial.X x : Poly σ) = 0 := by
            apply MvPolynomial.homogeneousComponent_eq_zero
            simp
          rw [hz]
          exact W.zero_mem
      | add j k =>
          simp only [hg] at hv
          obtain ⟨hj, hk, he⟩ := hv
          rw [he, π₂_add]
          exact W.add_mem (ih j hj (by omega)) (ih k hk (by omega))
      | scale c j =>
          simp only [hg] at hv
          obtain ⟨hj, he⟩ := hv
          rw [he]
          have hmem := W.smul_mem c (ih j hj (by omega))
          simpa only [π₂, MvPolynomial.homogeneousComponent_C_mul,
            MvPolynomial.smul_eq_C_mul] using hmem
      | multiply j k =>
          simp only [hg] at hv
          obtain ⟨hj, hk, he⟩ := hv
          have hjmem := ih j hj (by omega)
          have hkmem := ih k hk (by omega)
          have hseed : seed gates values i ∈ W := by
            apply Submodule.subset_span
            refine ⟨i, ?_, rfl⟩
            change i ∈ multiplicationGates n gates
            unfold multiplicationGates
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_range.mpr hi, by simp [hg, Gate.isMultiply]⟩
          have h1 : π₀ (values j) * π₂ (values k) ∈ W := by
            have hh := W.smul_mem (MvPolynomial.coeff 0 (values j)) hkmem
            simpa [π₀, MvPolynomial.homogeneousComponent_zero,
              MvPolynomial.smul_eq_C_mul] using hh
          have h2 : π₂ (values j) * π₀ (values k) ∈ W := by
            have hh := W.smul_mem (MvPolynomial.coeff 0 (values k)) hjmem
            simpa [π₀, MvPolynomial.homogeneousComponent_zero,
              MvPolynomial.smul_eq_C_mul, mul_comm] using hh
          rw [he, π₂_mul]
          exact W.add_mem (W.add_mem h1 (by simpa [seed, hg] using hseed)) h2
  exact hmain

/-- Explicitly choose one scalar coefficient for every multiplication gate.
Unused gates may receive coefficient zero; shared gate outputs are not copied. -/
theorem degree_two_as_gate_sum {σ : Type*} (n : ℕ) (gates : ℕ → Gate σ)
    (values : ℕ → Poly σ) (hvalid : Valid n gates values) (i : ℕ) (hi : i < n) :
    ∃ c : {j // j ∈ multiplicationGates n gates} → F,
      π₂ (values i) =
        ∑ j : {j // j ∈ multiplicationGates n gates},
          MvPolynomial.C (c j) * seed gates values j.val := by
  classical
  let I := {j // j ∈ multiplicationGates n gates}
  let v : I → Poly σ := fun j => seed gates values j.val
  have hrange : Set.range v =
      seed gates values '' (↑(multiplicationGates n gates) : Set ℕ) := by
    ext p
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩
      exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
  have hmem : π₂ (values i) ∈ Submodule.span F (Set.range v) := by
    rw [hrange]
    exact degree_two_in_seed_span n gates values hvalid i hi
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
  refine ⟨c, ?_⟩
  simpa only [v, MvPolynomial.smul_eq_C_mul] using hc.symm

def leftSeed {σ : Type*} (gates : ℕ → Gate σ) (values : ℕ → Poly σ) (i : ℕ) : Poly σ :=
  match gates i with
  | .multiply j _ => π₁ (values j)
  | _ => 0

def rightSeed {σ : Type*} (gates : ℕ → Gate σ) (values : ℕ → Poly σ) (i : ℕ) : Poly σ :=
  match gates i with
  | .multiply _ k => π₁ (values k)
  | _ => 0

theorem seed_eq_product {σ : Type*} (gates : ℕ → Gate σ)
    (values : ℕ → Poly σ) (i : ℕ) :
    seed gates values i = leftSeed gates values i * rightSeed gates values i := by
  cases hg : gates i <;> simp [seed, leftSeed, rightSeed, hg]

theorem leftSeed_homogeneous {σ : Type*} (gates : ℕ → Gate σ)
    (values : ℕ → Poly σ) (i : ℕ) : (leftSeed gates values i).IsHomogeneous 1 := by
  cases hg : gates i with
  | multiply j k =>
      simpa [leftSeed, hg, π₁] using
        MvPolynomial.homogeneousComponent_isHomogeneous 1 (values j)
  | constant c => simpa [leftSeed, hg] using MvPolynomial.isHomogeneous_zero σ F 1
  | input x => simpa [leftSeed, hg] using MvPolynomial.isHomogeneous_zero σ F 1
  | add j k => simpa [leftSeed, hg] using MvPolynomial.isHomogeneous_zero σ F 1
  | scale c j => simpa [leftSeed, hg] using MvPolynomial.isHomogeneous_zero σ F 1

/-- Evaluation of every ordinary degree-one homogeneous polynomial is a
linear functional on the space of variable assignments. -/
theorem homogeneous_one_evaluation_linear {σ : Type*} [Fintype σ]
    (p : Poly σ) (hp : p.IsHomogeneous 1) :
    ∃ l : (σ → F) →ₗ[F] F, ∀ x, MvPolynomial.eval x p = l x := by
  classical
  have hmem : p ∈ Submodule.span F (Set.range (MvPolynomial.X : σ → Poly σ)) := by
    rw [← MvPolynomial.homogeneousSubmodule_one_eq_span_X]
    exact hp
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
  let l : (σ → F) →ₗ[F] F :=
    ∑ u : σ, c u • (LinearMap.proj u : (σ → F) →ₗ[F] F)
  refine ⟨l, ?_⟩
  intro x
  rw [← hc]
  simp [l, MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_sum,
    MvPolynomial.eval_mul, LinearMap.sum_apply, LinearMap.smul_apply]

/-- A circuit with `t` multiplication gates has a common linear subspace of
codimension at most `t` on which its quadratic homogeneous component vanishes.
The trace permits arbitrary sharing and addition/constant multiplication. -/
theorem vanishes_on_subspace_of_codim_le_gates {σ : Type*} [Fintype σ]
    (n : ℕ) (gates : ℕ → Gate σ) (values : ℕ → Poly σ)
    (hvalid : Valid n gates values) (i : ℕ) (hi : i < n) :
    ∃ W : Submodule F (σ → F),
      Module.finrank F ((σ → F) ⧸ W) ≤ (multiplicationGates n gates).card ∧
      ∀ x ∈ W, MvPolynomial.eval x (π₂ (values i)) = 0 := by
  classical
  let I := {j // j ∈ multiplicationGates n gates}
  have hex : ∀ j : I, ∃ l : (σ → F) →ₗ[F] F,
      ∀ x, MvPolynomial.eval x (leftSeed gates values j.val) = l x := by
    intro j
    exact homogeneous_one_evaluation_linear _ (leftSeed_homogeneous gates values j.val)
  choose l hl using hex
  let L : (σ → F) →ₗ[F] (I → F) := LinearMap.pi fun j => l j
  refine ⟨L.ker, ?_, ?_⟩
  · calc
      Module.finrank F ((σ → F) ⧸ L.ker) = Module.finrank F (LinearMap.range L) :=
        L.quotKerEquivRange.finrank_eq
      _ ≤ Module.finrank F (I → F) := Submodule.finrank_le _
      _ = (multiplicationGates n gates).card := by simp [I, Module.finrank_pi]
  · intro x hx
    obtain ⟨c, hc⟩ := degree_two_as_gate_sum n gates values hvalid i hi
    rw [hc, MvPolynomial.eval_sum]
    apply Finset.sum_eq_zero
    intro j _
    have hx0 : L x = 0 := hx
    have hlj : l j x = 0 := by
      have hj := congrFun hx0 j
      simpa [L] using hj
    rw [seed_eq_product, MvPolynomial.eval_mul, MvPolynomial.eval_mul,
      MvPolynomial.eval_C, hl j x, hlj]
    simp

end

end QuadraticCircuitTrace


/-!
The converse gate-count construction for a coordinate subspace: a homogeneous
quadratic whose formal restriction becomes zero after killing the variables
in `s` is a sum of `s.card` products of linear forms. This deliberately does
not yet change arbitrary subspace coordinates or prove the complete polar-rank
classification.
-/

namespace QuadraticCoordinateUpper

open scoped BigOperators
open QuadraticHomogeneous

noncomputable section

abbrev F := ZMod 2
abbrev P (σ : Type*) := MvPolynomial σ F

/-- Formal vanishing after removing `s` implies membership in the ideal
generated by those variables. -/
theorem coordinate_zero_mem_ideal {σ : Type*} [DecidableEq σ]
    (q : P σ) (s : Finset σ)
    (hzero : MvPolynomial.killCompl
      (Subtype.val_injective : Function.Injective (Subtype.val : {i : σ // i ∉ s} → σ)) q = 0) :
    q ∈ Ideal.span (MvPolynomial.X '' (s : Set σ)) := by
  classical
  apply MvPolynomial.mem_ideal_span_X_image.mpr
  intro d hd
  by_contra hn
  push_neg at hn
  let f : {i : σ // i ∉ s} → σ := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have hrange : (↑d.support : Set σ) ⊆ Set.range f := by
    intro i hi
    refine ⟨⟨i, ?_⟩, rfl⟩
    intro his
    exact (Finsupp.mem_support_iff.mp hi) (hn i his)
  let e := d.comapDomain f hf.injOn
  have he : e.mapDomain f = d := Finsupp.mapDomain_comapDomain f hf d hrange
  have hc := MvPolynomial.coeff_killCompl (p := q) (s := e) hf
  rw [hzero, MvPolynomial.coeff_zero, he] at hc
  exact (MvPolynomial.mem_support_iff.mp hd) hc.symm

/-- A degree-two polynomial in a finite variable ideal has a homogeneous
linear coefficient for each generating variable. -/
theorem quadratic_ideal_linear_decomposition {σ : Type*} [DecidableEq σ]
    (q : P σ) (hq : q.IsHomogeneous 2) (s : Finset σ)
    (hmem : q ∈ Ideal.span (MvPolynomial.X '' (s : Set σ))) :
    ∃ c : s → P σ, (∀ i, (c i).IsHomogeneous 1) ∧
      q = ∑ i : s, c i * MvPolynomial.X i.val := by
  classical
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_image_finset_iff_exists_fun (P σ)).mp hmem
  refine ⟨fun i => π₁ (c i), ?_, ?_⟩
  · intro i
    exact MvPolynomial.homogeneousComponent_isHomogeneous 1 (c i)
  · have hproject := congrArg π₂ hc
    have hsum : π₂ (∑ i : s, c i * MvPolynomial.X i.val) =
        ∑ i : s, π₁ (c i) * MvPolynomial.X i.val := by
      change MvPolynomial.homogeneousComponent 2
          (∑ i : s, c i * MvPolynomial.X i.val) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      change π₂ (c i * MvPolynomial.X i.val) = _
      rw [π₂_mul]
      have hx := MvPolynomial.isHomogeneous_X F i.val
      simp [π₀, π₁, π₂, MvPolynomial.homogeneousComponent_of_mem hx]
    change π₂ (∑ i : s, c i * MvPolynomial.X i.val) = π₂ q at hproject
    rw [hsum, show π₂ q = q from MvPolynomial.homogeneousComponent_eq_self hq] at hproject
    exact hproject.symm

/-- A formal coordinate restriction gives an explicit product decomposition
with one product per killed variable. -/
theorem coordinate_restriction_product_decomposition {σ : Type*} [DecidableEq σ]
    (q : P σ) (hq : q.IsHomogeneous 2) (s : Finset σ)
    (hzero : MvPolynomial.killCompl
      (Subtype.val_injective : Function.Injective (Subtype.val : {i : σ // i ∉ s} → σ)) q = 0) :
    ∃ c : s → P σ, (∀ i, (c i).IsHomogeneous 1) ∧
      q = ∑ i : s, c i * MvPolynomial.X i.val :=
  quadratic_ideal_linear_decomposition q hq s (coordinate_zero_mem_ideal q s hzero)

/-- Pull a coordinate product decomposition back through an invertible linear
polynomial substitution. Both factors remain homogeneous linear forms. -/
theorem invertible_substitution_product_decomposition {σ τ : Type*}
    [DecidableEq σ] [DecidableEq τ]
    (q : P σ) (hq : q.IsHomogeneous 2) (s : Finset τ)
    (forward : σ → P τ) (backward : τ → P σ)
    (hforward : ∀ i, (forward i).IsHomogeneous 1)
    (hbackward : ∀ i, (backward i).IsHomogeneous 1)
    (hinverse : ∀ i, MvPolynomial.aeval backward (forward i) = MvPolynomial.X i)
    (hzero : MvPolynomial.killCompl
      (Subtype.val_injective : Function.Injective (Subtype.val : {i : τ // i ∉ s} → τ))
      (MvPolynomial.aeval forward q) = 0) :
    ∃ a b : s → P σ, (∀ i, (a i).IsHomogeneous 1) ∧
      (∀ i, (b i).IsHomogeneous 1) ∧ q = ∑ i : s, a i * b i := by
  have hq' : (MvPolynomial.aeval forward q).IsHomogeneous 2 := by
    simpa using hq.aeval forward hforward
  obtain ⟨c, hc, hdecomp⟩ :=
    coordinate_restriction_product_decomposition (MvPolynomial.aeval forward q) hq' s hzero
  refine ⟨fun i => MvPolynomial.aeval backward (c i), fun i => backward i.val, ?_, ?_, ?_⟩
  · intro i
    simpa using (hc i).aeval backward hbackward
  · intro i
    exact hbackward i.val
  · have hfun : (fun i => MvPolynomial.aeval backward (forward i)) =
        (MvPolynomial.X : σ → P σ) := by
      funext i
      exact hinverse i
    have hid : MvPolynomial.aeval backward (MvPolynomial.aeval forward q) = q := by
      have hh := MvPolynomial.comp_aeval_apply (f := forward) (MvPolynomial.aeval backward) q
      rw [hfun] at hh
      simpa only [MvPolynomial.aeval_X_left_apply] using hh
    calc
      q = MvPolynomial.aeval backward (MvPolynomial.aeval forward q) := hid.symm
      _ = MvPolynomial.aeval backward (∑ i : s, c i * MvPolynomial.X i.val) :=
        congrArg (MvPolynomial.aeval backward) hdecomp
      _ = ∑ i : s, MvPolynomial.aeval backward (c i) * backward i.val := by
        simp

end

end QuadraticCoordinateUpper


/-!
Upgrade the zero-on-points lower bound for F₂ quadratic circuits to zero
formal restriction under any linear parameterization of the subspace.
This is a lower-bound component, not the missing matching upper construction
or the full polar-rank classification.
-/

namespace QuadraticFormalRestriction

open QuadraticCircuitTrace QuadraticHomogeneous

noncomputable section

abbrev F := ZMod 2
abbrev P (σ : Type*) := MvPolynomial σ F

theorem eval_after_substitution {σ τ : Type*} (forms : σ → P τ)
    (x : τ → F) (q : P σ) :
    MvPolynomial.eval x (MvPolynomial.aeval forms q) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (forms i)) q := by
  symm
  simpa [MvPolynomial.aeval_def, Function.comp_def] using MvPolynomial.eval_assoc forms x q

/-- A homogeneous quadratic that vanishes after evaluating every value of a
linear substitution over F₂ is identically zero as an ordinary polynomial.
The degree-two condition is essential. -/
theorem formal_zero_of_all_evaluations {σ τ : Type*} (q : P σ)
    (hq : q.IsHomogeneous 2) (forms : σ → P τ)
    (hforms : ∀ i, (forms i).IsHomogeneous 1)
    (heval : ∀ x : τ → F,
      MvPolynomial.eval (fun i => MvPolynomial.eval x (forms i)) q = 0) :
    MvPolynomial.aeval forms q = 0 := by
  have hhom : (MvPolynomial.aeval forms q).IsHomogeneous 2 := by
    simpa using hq.aeval forms hforms
  apply MvPolynomial.IsHomogeneous.eq_zero_of_forall_eval_eq_zero_of_le_card hhom
  · intro x
    rw [eval_after_substitution]
    exact heval x
  · simpa [ZMod.card]

/-- At most t multiplication gates force formal zero restriction on a linear
subspace of codimension at most t, for every chosen linear parameterization of
that subspace. -/
theorem circuit_formal_zero_subspace {σ τ : Type*} [Fintype σ]
    (n : ℕ) (gates : ℕ → Gate σ) (values : ℕ → Poly σ)
    (hvalid : Valid n gates values) (i : ℕ) (hi : i < n) :
    ∃ W : Submodule F (σ → F),
      Module.finrank F ((σ → F) ⧸ W) ≤ (multiplicationGates n gates).card ∧
      ∀ forms : σ → P τ,
        (∀ j, (forms j).IsHomogeneous 1) →
        (∀ x : τ → F, (fun j => MvPolynomial.eval x (forms j)) ∈ W) →
        MvPolynomial.aeval forms (π₂ (values i)) = 0 := by
  obtain ⟨W, hcodim, hzero⟩ := vanishes_on_subspace_of_codim_le_gates n gates values hvalid i hi
  refine ⟨W, hcodim, ?_⟩
  intro forms hforms hmap
  apply formal_zero_of_all_evaluations (π₂ (values i))
    (MvPolynomial.homogeneousComponent_isHomogeneous 2 (values i)) forms hforms
  intro x
  exact hzero _ (hmap x)

end

end QuadraticFormalRestriction


/-!
Connect arbitrary linear equivalences of a finite assignment space to
invertible polynomial substitutions and the coordinate upper construction.
This is not yet the classification of all quadratic forms by polar rank.
-/

namespace QuadraticLinearChange

open scoped BigOperators
open QuadraticFormalRestriction QuadraticCoordinateUpper

noncomputable section

abbrev F := ZMod 2
abbrev P (σ : Type*) := MvPolynomial σ F

variable {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

/-- The polynomial expression for one coordinate of a linear map. -/
def linearForms (L : (τ → F) →ₗ[F] (σ → F)) (i : σ) : P τ :=
  ∑ j : τ, MvPolynomial.C (L (Pi.single j 1) i) * MvPolynomial.X j

theorem linearForms_homogeneous (L : (τ → F) →ₗ[F] (σ → F)) (i : σ) :
    (linearForms L i).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  exact (MvPolynomial.isHomogeneous_X F j).C_mul _

theorem vector_as_sum_single (x : τ → F) :
    (∑ j : τ, x j • Pi.single j (1 : F)) = x := by
  funext i
  simp [Finset.sum_apply, Pi.single_apply, mul_ite]

/-- These expressions evaluate to the corresponding linear map. -/
theorem eval_linearForms (L : (τ → F) →ₗ[F] (σ → F)) (x : τ → F) (i : σ) :
    MvPolynomial.eval x (linearForms L i) = L x i := by
  have hx : L x = ∑ j : τ, x j • L (Pi.single j 1) := by
    conv_lhs => rw [← vector_as_sum_single x]
    simp
  rw [hx]
  simp [linearForms, MvPolynomial.eval_sum, MvPolynomial.eval_mul,
    Finset.sum_apply, mul_comm]

/-- The polynomial substitutions induced by inverse linear maps compose to
the identity as formal polynomials, not merely on Boolean inputs. -/
theorem inverse_linearForms (e : (τ → F) ≃ₗ[F] (σ → F)) (i : σ) :
    MvPolynomial.aeval (linearForms e.symm.toLinearMap)
      (linearForms e.toLinearMap i) = MvPolynomial.X i := by
  have hl : (MvPolynomial.aeval (linearForms e.symm.toLinearMap)
      (linearForms e.toLinearMap i)).IsHomogeneous 1 := by
    simpa using (linearForms_homogeneous e.toLinearMap i).aeval
      (linearForms e.symm.toLinearMap) (linearForms_homogeneous e.symm.toLinearMap)
  apply MvPolynomial.IsHomogeneous.funext_of_le_card hl (MvPolynomial.isHomogeneous_X F i)
  · intro x
    rw [eval_after_substitution]
    have hx : (fun j => MvPolynomial.eval x (linearForms e.symm.toLinearMap j)) = e.symm x := by
      funext j
      exact eval_linearForms e.symm.toLinearMap x j
    rw [hx, eval_linearForms]
    simp
  · simpa [ZMod.card]

/-- Given an invertible linear change to coordinates in which killing `s`
makes the quadratic zero, return one linear-factor product per coordinate. -/
theorem coordinate_change_product_decomposition (q : P σ) (hq : q.IsHomogeneous 2)
    (s : Finset τ) (e : (τ → F) ≃ₗ[F] (σ → F))
    (hzero : MvPolynomial.killCompl
      (Subtype.val_injective : Function.Injective (Subtype.val : {i : τ // i ∉ s} → τ))
      (MvPolynomial.aeval (linearForms e.toLinearMap) q) = 0) :
    ∃ a b : s → P σ, (∀ i, (a i).IsHomogeneous 1) ∧
      (∀ i, (b i).IsHomogeneous 1) ∧ q = ∑ i : s, a i * b i :=
  invertible_substitution_product_decomposition q hq s
    (linearForms e.toLinearMap) (linearForms e.symm.toLinearMap)
    (linearForms_homogeneous e.toLinearMap) (linearForms_homogeneous e.symm.toLinearMap)
    (inverse_linearForms e) hzero

/-- Vanishing on a coordinate subspace yields formal zero after the
corresponding variables are killed. -/
theorem kill_zero_of_coordinate_vanishing (q : P τ) (hq : q.IsHomogeneous 2)
    (s : Finset τ)
    (hzero : ∀ x : τ → F, (∀ i ∈ s, x i = 0) → MvPolynomial.eval x q = 0) :
    MvPolynomial.killCompl
      (Subtype.val_injective : Function.Injective (Subtype.val : {i : τ // i ∉ s} → τ)) q = 0 := by
  classical
  let I := {i : τ // i ∉ s}
  let forms : τ → P I := fun i => if hi : i ∈ s then 0 else MvPolynomial.X ⟨i, hi⟩
  have hforms : ∀ i, (forms i).IsHomogeneous 1 := by
    intro i
    by_cases hi : i ∈ s
    · simpa [forms, hi] using MvPolynomial.isHomogeneous_zero I F 1
    · simpa [forms, hi] using MvPolynomial.isHomogeneous_X F (⟨i, hi⟩ : I)
  have hkill :
      MvPolynomial.killCompl
        (Subtype.val_injective : Function.Injective (Subtype.val : I → τ)) =
        MvPolynomial.aeval forms := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : i ∈ s
    · have hn : i ∉ Set.range (Subtype.val : I → τ) := by
        rintro ⟨j, hj⟩
        exact j.property (hj ▸ hi)
      simp [MvPolynomial.killCompl, forms, hi, hn]
    · have hy : i ∈ Set.range (Subtype.val : I → τ) := ⟨⟨i, hi⟩, rfl⟩
      have he : (Equiv.ofInjective (Subtype.val : I → τ) Subtype.val_injective).symm
          ⟨i, hy⟩ = (⟨i, hi⟩ : I) := by
        simpa using Equiv.ofInjective_symm_apply
          (Subtype.val_injective : Function.Injective (Subtype.val : I → τ)) (⟨i, hi⟩ : I)
      simp [MvPolynomial.killCompl, forms, hi, hy, he]
  rw [hkill]
  apply formal_zero_of_all_evaluations q hq forms hforms
  intro y
  apply hzero
  intro i hi
  simp [forms, hi]

/-- A change of basis whose first coordinates parametrize a zero subspace
gives the product upper bound directly from pointwise vanishing. -/
theorem product_decomposition_of_coordinate_vanishing (q : P σ)
    (hq : q.IsHomogeneous 2) (s : Finset τ)
    (e : (τ → F) ≃ₗ[F] (σ → F))
    (hzero : ∀ x : τ → F, (∀ i ∈ s, x i = 0) → MvPolynomial.eval (e x) q = 0) :
    ∃ a b : s → P σ, (∀ i, (a i).IsHomogeneous 1) ∧
      (∀ i, (b i).IsHomogeneous 1) ∧ q = ∑ i : s, a i * b i := by
  apply coordinate_change_product_decomposition q hq s e
  apply kill_zero_of_coordinate_vanishing
  · simpa using hq.aeval (linearForms e.toLinearMap) (linearForms_homogeneous e.toLinearMap)
  · intro x hx
    rw [eval_after_substitution]
    have hvec : (fun i => MvPolynomial.eval x (linearForms e.toLinearMap i)) = e x := by
      funext i
      exact eval_linearForms e.toLinearMap x i
    rw [hvec]
    exact hzero x hx

end

end QuadraticLinearChange


/-!
Coordinate an arbitrary zero subspace of a homogeneous quadratic over F₂
and derive one linear-form product per codimension. This is a mathematical
decomposition theorem, not the still-missing polar-rank classification or
an explicit arithmetic DAG implementation.
-/

namespace QuadraticZeroSubspace

open scoped BigOperators
open QuadraticLinearChange

noncomputable section

abbrev F := ZMod 2
abbrev P (σ : Type*) := MvPolynomial σ F

variable {σ : Type*} [Fintype σ]

/-- A quadratic vanishing on a linear subspace can be decomposed using as
many products as the subspace's codimension. -/
theorem decomposition_of_zero_subspace (q : P σ) (hq : q.IsHomogeneous 2)
    (W : Submodule F (σ → F))
    (hzero : ∀ x ∈ W, MvPolynomial.eval x q = 0) :
    ∃ a b : Fin (Module.finrank F ((σ → F) ⧸ W)) → P σ,
      (∀ i, (a i).IsHomogeneous 1) ∧ (∀ i, (b i).IsHomogeneous 1) ∧
      q = ∑ i, a i * b i := by
  classical
  obtain ⟨C, hC⟩ := W.exists_isCompl
  let I := Fin (Module.finrank F W)
  let J := Fin (Module.finrank F C)
  let p := LinearEquiv.sumArrowLequivProdArrow I J F F
  let u : (I → F) ≃ₗ[F] W := (Module.finBasis F W).equivFun.symm
  let v : (J → F) ≃ₗ[F] C := (Module.finBasis F C).equivFun.symm
  let e : (I ⊕ J → F) ≃ₗ[F] (σ → F) :=
    (p.trans (u.prodCongr v)).trans (W.prodEquivOfIsCompl C hC)
  let s : Finset (I ⊕ J) := Finset.univ.image Sum.inr
  have hs : s.card = Module.finrank F ((σ → F) ⧸ W) := by
    have hc : Module.finrank F ((σ → F) ⧸ W) = Module.finrank F C :=
      (W.quotientEquivOfIsCompl C hC).finrank_eq
    simp [s, Finset.card_image_of_injective _ Sum.inr_injective, J, hc]
  have hcoord : ∀ x : I ⊕ J → F, (∀ i ∈ s, x i = 0) →
      MvPolynomial.eval (e x) q = 0 := by
    intro x hx
    have hv : (fun j : J => x (Sum.inr j)) = 0 := by
      funext j
      exact hx (Sum.inr j) (by simp [s])
    have heW : e x ∈ W := by
      change W.prodEquivOfIsCompl C hC (u (p x).1, v (p x).2) ∈ W
      have hp : (p x).2 = 0 := by
        change (fun j : J => x (Sum.inr j)) = 0
        exact hv
      rw [Submodule.coe_prodEquivOfIsCompl', hp, map_zero]
      simpa using (u (p x).1).property
    exact hzero (e x) heW
  obtain ⟨a, b, ha, hb, hab⟩ :=
    product_decomposition_of_coordinate_vanishing q hq s e hcoord
  let r : Fin (Module.finrank F ((σ → F) ⧸ W)) ≃ s :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs)).symm
  refine ⟨fun i => a (r i), fun i => b (r i), ?_, ?_, ?_⟩
  · intro i
    exact ha (r i)
  · intro i
    exact hb (r i)
  · calc
      q = ∑ j : s, a j * b j := hab
      _ = ∑ i, a (r i) * b (r i) := (Equiv.sum_comp r (fun j => a j * b j)).symm

/-- A budget measured in products of homogeneous linear polynomials. -/
def ProductBudget (q : P σ) (t : ℕ) : Prop :=
  ∃ d ≤ t, ∃ a b : Fin d → P σ,
    (∀ i, (a i).IsHomogeneous 1) ∧ (∀ i, (b i).IsHomogeneous 1) ∧
    q = ∑ i, a i * b i

/-- A budget measured in the codimension of a zero subspace. -/
def ZeroSubspaceBudget (q : P σ) (t : ℕ) : Prop :=
  ∃ W : Submodule F (σ → F),
    Module.finrank F ((σ → F) ⧸ W) ≤ t ∧
    ∀ x ∈ W, MvPolynomial.eval x q = 0

/-- For homogeneous quadratics over F₂, the linear-product budget equals
the minimum codimension of a zero subspace. -/
theorem product_budget_iff_zero_subspace (q : P σ) (hq : q.IsHomogeneous 2)
    (t : ℕ) : ProductBudget q t ↔ ZeroSubspaceBudget q t := by
  classical
  constructor
  · rintro ⟨d, hd, a, b, ha, hb, hab⟩
    have hex : ∀ i : Fin d, ∃ l : (σ → F) →ₗ[F] F,
        ∀ x, MvPolynomial.eval x (a i) = l x := by
      intro i
      exact QuadraticCircuitTrace.homogeneous_one_evaluation_linear (a i) (ha i)
    choose l hl using hex
    let L : (σ → F) →ₗ[F] (Fin d → F) := LinearMap.pi fun i => l i
    refine ⟨L.ker, ?_, ?_⟩
    · calc
        Module.finrank F ((σ → F) ⧸ L.ker) = Module.finrank F (LinearMap.range L) :=
          L.quotKerEquivRange.finrank_eq
        _ ≤ Module.finrank F (Fin d → F) := Submodule.finrank_le _
        _ = d := by simp
        _ ≤ t := hd
    · intro x hx
      have hx0 : L x = 0 := hx
      rw [hab, MvPolynomial.eval_sum]
      apply Finset.sum_eq_zero
      intro i _
      have hli : l i x = 0 := by
        have hh := congrFun hx0 i
        simpa [L] using hh
      rw [MvPolynomial.eval_mul, hl i x, hli, zero_mul]
  · rintro ⟨W, hcodim, hzero⟩
    obtain ⟨a, b, ha, hb, hab⟩ := decomposition_of_zero_subspace q hq W hzero
    exact ⟨Module.finrank F ((σ → F) ⧸ W), hcodim, a, b, ha, hb, hab⟩

end

end QuadraticZeroSubspace


/-!
Explicit arithmetic-tree construction for the zero-subspace upper bound.
Addition, variables and constants are free; only multiplication nodes are
counted. The separate polar-rank classification remains unproved here.
-/

namespace QuadraticCircuitSize

open scoped BigOperators
open ChainCertificateSize QuadraticZeroSubspace

noncomputable section

abbrev F := ZMod 2
abbrev P (σ : Type*) := MvPolynomial σ F

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem mulCount_sumCircuit (n : ℕ) (f : Fin n → Circuit σ) :
    mulCount (sumCircuit n f) = ∑ i : Fin n, mulCount (f i) := by
  induction n with
  | zero => simp [sumCircuit, mulCount]
  | succ n ih => simp [sumCircuit, mulCount, Fin.sum_univ_succ, ih]

/-- Every homogeneous linear F₂ polynomial is evaluated by a tree with no
multiplication nodes. -/
theorem linear_form_circuit (p : P σ) (hp : p.IsHomogeneous 1) :
    ∃ c : Circuit σ, value c = p ∧ mulCount c = 0 := by
  classical
  have hmem : p ∈ Submodule.span F (Set.range (MvPolynomial.X : σ → P σ)) := by
    rw [← MvPolynomial.homogeneousSubmodule_one_eq_span_X]
    exact hp
  obtain ⟨coeff, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
  let e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  let term : Fin (Fintype.card σ) → Circuit σ := fun i =>
    if coeff (e i) = 0 then .zero else .var (e i)
  have heval : ∀ i, value (term i) = coeff (e i) • MvPolynomial.X (e i) := by
    intro i
    have htwo : ∀ z : F, z = 0 ∨ z = 1 := by
      intro z
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases htwo (coeff (e i)) with hz | ho
    · simp [term, hz, value]
    · simp [term, ho, value]
  have hcount : ∀ i, mulCount (term i) = 0 := by
    intro i
    by_cases hz : coeff (e i) = 0 <;> simp [term, hz, mulCount]
  refine ⟨sumCircuit (Fintype.card σ) term, ?_, ?_⟩
  · rw [value_sumCircuit]
    simp_rw [heval]
    exact (Equiv.sum_comp e (fun i => coeff i • MvPolynomial.X i)).trans hcoeff
  · rw [mulCount_sumCircuit]
    simp [hcount]

/-- Each linear product costs one multiplication node, with no hidden
multiplications in its factors. -/
theorem product_budget_has_tree (q : P σ) (t : ℕ) (h : ProductBudget q t) :
    ∃ c : Circuit σ, value c = q ∧ mulCount c ≤ t := by
  classical
  rcases h with ⟨d, hd, a, b, ha, hb, hab⟩
  have hexA : ∀ i, ∃ c : Circuit σ, value c = a i ∧ mulCount c = 0 :=
    fun i => linear_form_circuit (a i) (ha i)
  have hexB : ∀ i, ∃ c : Circuit σ, value c = b i ∧ mulCount c = 0 :=
    fun i => linear_form_circuit (b i) (hb i)
  choose ca hca using hexA
  choose cb hcb using hexB
  let result := sumCircuit d (fun i => Circuit.mul (ca i) (cb i))
  refine ⟨result, ?_, ?_⟩
  · rw [show result = sumCircuit d (fun i => Circuit.mul (ca i) (cb i)) from rfl,
      value_sumCircuit]
    simp only [value, (hca _).1, (hcb _).1]
    exact hab.symm
  · rw [show result = sumCircuit d (fun i => Circuit.mul (ca i) (cb i)) from rfl,
      mulCount_sumCircuit]
    simp only [mulCount, (hca _).2, (hcb _).2, add_zero, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, mul_one]
    exact hd

/-- A zero subspace of codimension at most t gives a complete F₂ arithmetic
tree using at most t multiplication nodes. -/
theorem zero_subspace_has_tree (q : P σ) (hq : q.IsHomogeneous 2) (t : ℕ)
    (h : ZeroSubspaceBudget q t) :
    ∃ c : Circuit σ, value c = q ∧ mulCount c ≤ t :=
  product_budget_has_tree q t ((product_budget_iff_zero_subspace q hq t).mpr h)

private theorem product_budget_zero (t : ℕ) : ProductBudget (0 : P σ) t := by
  refine ⟨0, Nat.zero_le _, Fin.elim0, Fin.elim0, ?_, ?_, ?_⟩ <;> simp

private theorem product_budget_one (a b : P σ) (ha : a.IsHomogeneous 1)
    (hb : b.IsHomogeneous 1) : ProductBudget (a * b) 1 := by
  refine ⟨1, le_rfl, fun _ => a, fun _ => b, ?_, ?_, ?_⟩
  · intro i
    exact ha
  · intro i
    exact hb
  · simp

private theorem product_budget_add (p q : P σ) (m n : ℕ)
    (hp : ProductBudget p m) (hq : ProductBudget q n) : ProductBudget (p + q) (m + n) := by
  rcases hp with ⟨d, hd, a, b, ha, hb, hab⟩
  rcases hq with ⟨e, he, a', b', ha', hb', ha'b'⟩
  refine ⟨d + e, Nat.add_le_add hd he, Fin.append a a', Fin.append b b', ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa using ha j
    · intro j
      simpa using ha' j
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa using hb j
    · intro j
      simpa using hb' j
  · rw [hab, ha'b', Fin.sum_univ_add]
    simp

private theorem product_budget_scale (p : P σ) (t : ℕ) (c : F)
    (hp : ProductBudget p t) : ProductBudget (MvPolynomial.C c * p) t := by
  rcases hp with ⟨d, hd, a, b, ha, hb, hab⟩
  refine ⟨d, hd, fun i => MvPolynomial.C c * a i, b, ?_, hb, ?_⟩
  · intro i
    exact (ha i).C_mul c
  · rw [hab, Finset.mul_sum]
    simp only [mul_assoc]

/-- Every multiplication node creates at most one new product of linear
homogeneous parts, even if intermediate gates have higher degree. -/
theorem tree_quadratic_product_budget (c : Circuit σ) :
    ProductBudget (QuadraticHomogeneous.π₂ (value c)) (mulCount c) := by
  classical
  induction c with
  | zero =>
      have hz : QuadraticHomogeneous.π₂ (value (Circuit.zero : Circuit σ)) = 0 := by
        simp [value, QuadraticHomogeneous.π₂]
      rw [hz]
      exact product_budget_zero 0
  | one =>
      have hz : QuadraticHomogeneous.π₂ (value (Circuit.one : Circuit σ)) = 0 := by
        apply MvPolynomial.homogeneousComponent_eq_zero
        simp [value]
      rw [hz]
      exact product_budget_zero 0
  | var x =>
      have hz : QuadraticHomogeneous.π₂ (value (Circuit.var x)) = 0 := by
        apply MvPolynomial.homogeneousComponent_eq_zero
        simp [value]
      rw [hz]
      exact product_budget_zero 0
  | add a b ha hb =>
      change ProductBudget (QuadraticHomogeneous.π₂ (value a + value b))
        (mulCount a + mulCount b)
      rw [QuadraticHomogeneous.π₂_add]
      exact product_budget_add _ _ _ _ ha hb
  | mul a b ha hb =>
      change ProductBudget (QuadraticHomogeneous.π₂ (value a * value b))
        (1 + mulCount a + mulCount b)
      rw [QuadraticHomogeneous.π₂_mul]
      have h0a : QuadraticHomogeneous.π₀ (value a) = MvPolynomial.C (MvPolynomial.coeff 0 (value a)) := by
        simp [QuadraticHomogeneous.π₀, MvPolynomial.homogeneousComponent_zero]
      have h0b : QuadraticHomogeneous.π₀ (value b) = MvPolynomial.C (MvPolynomial.coeff 0 (value b)) := by
        simp [QuadraticHomogeneous.π₀, MvPolynomial.homogeneousComponent_zero]
      rw [h0a, h0b]
      have h1 := product_budget_scale _ _ (MvPolynomial.coeff 0 (value a)) hb
      have h2 := product_budget_one (QuadraticHomogeneous.π₁ (value a))
        (QuadraticHomogeneous.π₁ (value b))
        (MvPolynomial.homogeneousComponent_isHomogeneous 1 (value a))
        (MvPolynomial.homogeneousComponent_isHomogeneous 1 (value b))
      have h3 := product_budget_scale _ _ (MvPolynomial.coeff 0 (value b)) ha
      have hall := product_budget_add _ _ _ _ (product_budget_add _ _ _ _ h1 h2) h3
      simpa only [mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hall

/-- Exact F₂ arithmetic-tree characterization: the fewest multiplication
nodes equals the minimum codimension of a zero subspace. -/
theorem tree_budget_iff_zero_subspace (q : P σ) (hq : q.IsHomogeneous 2)
    (t : ℕ) :
    (∃ c : Circuit σ, value c = q ∧ mulCount c ≤ t) ↔ ZeroSubspaceBudget q t := by
  constructor
  · rintro ⟨c, hc, ht⟩
    have hp := tree_quadratic_product_budget c
    rw [hc, show QuadraticHomogeneous.π₂ q = q from MvPolynomial.homogeneousComponent_eq_self hq] at hp
    obtain ⟨W, hcodim, hzero⟩ :=
      (product_budget_iff_zero_subspace q hq (mulCount c)).mp hp
    exact ⟨W, hcodim.trans ht, hzero⟩
  · exact zero_subspace_has_tree q hq t

/-- Even a shared DAG with arbitrary intermediate degrees has a zero
subspace whose codimension is bounded by its multiplication gates. -/
theorem dag_implies_zero_subspace (q : P σ) (hq : q.IsHomogeneous 2)
    (n : ℕ) (gates : ℕ → QuadraticCircuitTrace.Gate σ)
    (values : ℕ → QuadraticCircuitTrace.Poly σ)
    (hvalid : QuadraticCircuitTrace.Valid n gates values) (i : ℕ) (hi : i < n)
    (hout : values i = q) :
    ZeroSubspaceBudget q (QuadraticCircuitTrace.multiplicationGates n gates).card := by
  obtain ⟨W, hcodim, hzero⟩ :=
    QuadraticCircuitTrace.vanishes_on_subspace_of_codim_le_gates n gates values hvalid i hi
  refine ⟨W, hcodim, ?_⟩
  intro x hx
  have hh := hzero x hx
  rw [hout, show QuadraticHomogeneous.π₂ q = q from
    MvPolynomial.homogeneousComponent_eq_self hq] at hh
  exact hh

/-- Any valid shared DAG for an F₂ homogeneous quadratic can be replaced by
an arithmetic tree with no more multiplication nodes. -/
theorem dag_has_no_more_expensive_tree (q : P σ) (hq : q.IsHomogeneous 2)
    (n : ℕ) (gates : ℕ → QuadraticCircuitTrace.Gate σ)
    (values : ℕ → QuadraticCircuitTrace.Poly σ)
    (hvalid : QuadraticCircuitTrace.Valid n gates values) (i : ℕ) (hi : i < n)
    (hout : values i = q) :
    ∃ c : Circuit σ, value c = q ∧
      mulCount c ≤ (QuadraticCircuitTrace.multiplicationGates n gates).card :=
  zero_subspace_has_tree q hq _ (dag_implies_zero_subspace q hq n gates values hvalid i hi hout)

end

end QuadraticCircuitSize


/-!
An elementary auxiliary bound for the polarization of a product of two linear
forms over `𝔽₂`.  This is one reusable ingredient, not a general circuit result.
-/

namespace QuadraticPolarAux

abbrev F₂ := ZMod 2

variable {V : Type*} [AddCommGroup V] [Module F₂ V]
  [FiniteDimensional F₂ V]

/-- The quadratic form which is the product of the two linear forms. -/
def productQuadratic (a b : V →ₗ[F₂] F₂) (x : V) : F₂ := a x * b x

/-- The linear map sending `x` to the linear functional
`a(x) • b + b(x) • a`. -/
def productPolarMap (a b : V →ₗ[F₂] F₂) : V →ₗ[F₂] (V →ₗ[F₂] F₂) where
  toFun x := (a x) • b + (b x) • a
  map_add' x y := by
    ext z
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add]
    ring
  map_smul' c x := by
    ext z
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply]
    ring

/-- Applying the displayed linear functional to `y` gives the polarization
`q(x+y)+q(x)+q(y)`; this is proved from the definition of `q`. -/
theorem productPolarMap_apply_eq_polarization
    (a b : V →ₗ[F₂] F₂) (x y : V) :
    productPolarMap a b x y =
      productQuadratic a b (x + y) + productQuadratic a b x + productQuadratic a b y := by
  change a x * b y + b x * a y =
    a (x + y) * b (x + y) + a x * b x + a y * b y
  simp only [map_add]
  calc
    a x * b y + b x * a y =
        (a x * b y + b x * a y) + (a x * b x + a x * b x) +
          (a y * b y + a y * b y) := by simp [CharTwo.add_self_eq_zero]
    _ = (a x + a y) * (b x + b y) + a x * b x + a y * b y := by ring

/-- The image of the polarization map is contained in the span of its two
linear-form generators. -/
theorem productPolarMap_range_le_span (a b : V →ₗ[F₂] F₂) :
    LinearMap.range (productPolarMap a b) ≤
      Submodule.span F₂ ({a, b} : Set (V →ₗ[F₂] F₂)) := by
  intro f hf
  rcases hf with ⟨x, rfl⟩
  change (a x) • b + (b x) • a ∈
    Submodule.span F₂ ({a, b} : Set (V →ₗ[F₂] F₂))
  apply add_mem
  · exact (Submodule.span F₂ ({a, b} : Set (V →ₗ[F₂] F₂))).smul_mem _
      (Submodule.subset_span (by simp))
  · exact (Submodule.span F₂ ({a, b} : Set (V →ₗ[F₂] F₂))).smul_mem _
      (Submodule.subset_span (by simp))

/-- Consequently the rank of this map is at most two. -/
theorem productPolarMap_rank_le_two (a b : V →ₗ[F₂] F₂) :
    Module.finrank F₂ (LinearMap.range (productPolarMap a b)) ≤ 2 := by
  classical
  have hrange := productPolarMap_range_le_span (V := V) a b
  calc
    Module.finrank F₂ (LinearMap.range (productPolarMap a b)) ≤
        Module.finrank F₂ (Submodule.span F₂ ({a, b} : Set (V →ₗ[F₂] F₂))) :=
      Submodule.finrank_mono hrange
    _ ≤ ({a, b} : Finset (V →ₗ[F₂] F₂)).card := by
      have hpair :
          (({a, b} : Finset (V →ₗ[F₂] F₂)) : Set (V →ₗ[F₂] F₂)) =
            ({a, b} : Set (V →ₗ[F₂] F₂)) := by
        ext f
        simp
      rw [← hpair]
      exact finrank_span_finset_le_card (R := F₂) ({a, b} : Finset (V →ₗ[F₂] F₂))
    _ ≤ 2 := Finset.card_le_two

/-- The sum of products is a restricted quadratic representation, not a
general arithmetic circuit with arbitrary intermediate gates. -/
def sumProductQuadratic
    (factors : List ((V →ₗ[F₂] F₂) × (V →ₗ[F₂] F₂))) (x : V) : F₂ :=
  (factors.map fun p => productQuadratic p.1 p.2 x).sum

def sumProductPolarMap
    (factors : List ((V →ₗ[F₂] F₂) × (V →ₗ[F₂] F₂))) :
    V →ₗ[F₂] (V →ₗ[F₂] F₂) :=
  (factors.map fun p => productPolarMap p.1 p.2).sum

/-- Polarization of a sum of products is the sum of their polarizations. -/
theorem sumProductPolarMap_apply_eq_polarization
    (factors : List ((V →ₗ[F₂] F₂) × (V →ₗ[F₂] F₂))) (x y : V) :
    sumProductPolarMap factors x y =
      sumProductQuadratic factors (x + y) +
        sumProductQuadratic factors x + sumProductQuadratic factors y := by
  induction factors with
  | nil => simp [sumProductPolarMap, sumProductQuadratic]
  | cons p rest ih =>
      change productPolarMap p.1 p.2 x y + sumProductPolarMap rest x y =
        (productQuadratic p.1 p.2 (x + y) + sumProductQuadratic rest (x + y)) +
          (productQuadratic p.1 p.2 x + sumProductQuadratic rest x) +
          (productQuadratic p.1 p.2 y + sumProductQuadratic rest y)
      rw [productPolarMap_apply_eq_polarization, ih]
      ring

/-- A sum of `t` products of linear forms has polar rank at most `2t`. -/
theorem sumProductPolarMap_rank_le
    (factors : List ((V →ₗ[F₂] F₂) × (V →ₗ[F₂] F₂))) :
    Module.finrank F₂ (LinearMap.range (sumProductPolarMap factors)) ≤
      2 * factors.length := by
  induction factors with
  | nil =>
      change Module.finrank F₂
        (LinearMap.range (0 : V →ₗ[F₂] (V →ₗ[F₂] F₂))) ≤ 0
      rw [LinearMap.range_zero]
      exact le_of_eq (finrank_bot F₂ (V →ₗ[F₂] F₂))
  | cons p rest ih =>
      change Module.finrank F₂
        (LinearMap.range (productPolarMap p.1 p.2 + sumProductPolarMap rest)) ≤
          2 * (rest.length + 1)
      calc
        _ ≤ Module.finrank F₂ (LinearMap.range (productPolarMap p.1 p.2)) +
            Module.finrank F₂ (LinearMap.range (sumProductPolarMap rest)) :=
          (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
            (Submodule.finrank_add_le_finrank_add_finrank _ _)
        _ ≤ 2 + 2 * rest.length :=
          Nat.add_le_add (productPolarMap_rank_le_two p.1 p.2) ih
        _ = 2 * (rest.length + 1) := by ring

end QuadraticPolarAux


/-!
The polar-rank lower bound now applies to arbitrary valid shared arithmetic
DAGs, not just sums presented in advance. This is a lower bound and a special
pure-square case; it is not the full split/nonsplit classification.
-/

namespace QuadraticPolarCircuit

open scoped BigOperators
open ChainCertificateSize QuadraticZeroSubspace QuadraticCircuitSize QuadraticPolarAux

noncomputable section

abbrev F := ZMod 2
abbrev P (σ : Type*) := MvPolynomial σ F

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Every linear-product representation bounds the rank of the actual
polar map by twice the number of products. -/
theorem product_budget_polar_rank_le (q : P σ)
    (B : (σ → F) →ₗ[F] ((σ → F) →ₗ[F] F)) (hB : IsPolarMap q B)
    (t : ℕ) (hbudget : ProductBudget q t) :
    Module.finrank F (LinearMap.range B) ≤ 2 * t := by
  classical
  rcases hbudget with ⟨d, hd, a, b, ha, hb, hab⟩
  have hexa : ∀ i : Fin d, ∃ l : (σ → F) →ₗ[F] F,
      ∀ x, MvPolynomial.eval x (a i) = l x := by
    intro i
    exact QuadraticCircuitTrace.homogeneous_one_evaluation_linear (a i) (ha i)
  have hexb : ∀ i : Fin d, ∃ l : (σ → F) →ₗ[F] F,
      ∀ x, MvPolynomial.eval x (b i) = l x := by
    intro i
    exact QuadraticCircuitTrace.homogeneous_one_evaluation_linear (b i) (hb i)
  choose la hla using hexa
  choose lb hlb using hexb
  let factors := List.ofFn (fun i : Fin d => (la i, lb i))
  have hfun : ∀ x, MvPolynomial.eval x q = sumProductQuadratic factors x := by
    intro x
    rw [hab, MvPolynomial.eval_sum]
    simp [sumProductQuadratic, factors, List.map_ofFn, List.sum_ofFn,
      productQuadratic, MvPolynomial.eval_mul, hla, hlb]
  have heq : B = sumProductPolarMap factors := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rw [hB x y, sumProductPolarMap_apply_eq_polarization]
    simp [hfun]
  have hr : Module.finrank F (LinearMap.range (sumProductPolarMap factors)) ≤ 2 * d := by
    simpa only [factors, List.length_ofFn] using sumProductPolarMap_rank_le factors
  rw [heq]
  exact hr.trans (Nat.mul_le_mul_left 2 hd)

/-- The polar-rank lower bound for any shared DAG, including cancellation
and arbitrary higher-degree intermediate values. -/
theorem dag_polar_rank_le (q : P σ) (hq : q.IsHomogeneous 2)
    (B : (σ → F) →ₗ[F] ((σ → F) →ₗ[F] F)) (hB : IsPolarMap q B)
    (n : ℕ) (gates : ℕ → QuadraticCircuitTrace.Gate σ)
    (values : ℕ → QuadraticCircuitTrace.Poly σ)
    (hvalid : QuadraticCircuitTrace.Valid n gates values) (i : ℕ) (hi : i < n)
    (hout : values i = q) :
    Module.finrank F (LinearMap.range B) ≤
      2 * (QuadraticCircuitTrace.multiplicationGates n gates).card := by
  apply product_budget_polar_rank_le q B hB
  apply (product_budget_iff_zero_subspace q hq _).mpr
  exact dag_implies_zero_subspace q hq n gates values hvalid i hi hout

/-- Zero multiplication nodes cannot compute a nonzero homogeneous quadratic. -/
theorem nonzero_quadratic_needs_multiplication (q : P σ) (hq : q.IsHomogeneous 2)
    (hne : q ≠ 0) (c : Circuit σ) (hc : value c = q) : 1 ≤ mulCount c := by
  by_contra hn
  have hz : mulCount c = 0 := by omega
  have hp := tree_quadratic_product_budget c
  rw [hc, show QuadraticHomogeneous.π₂ q = q from MvPolynomial.homogeneousComponent_eq_self hq,
    hz] at hp
  rcases hp with ⟨d, hd, a, b, ha, hb, hab⟩
  have hd0 : d = 0 := by omega
  subst d
  apply hne
  simpa using hab

/-- Every nonzero square of a homogeneous linear form has exact arithmetic
multiplication count one. -/
theorem nonzero_linear_square_exact (p : P σ) (hp : p.IsHomogeneous 1)
    (hne : p ≠ 0) :
    (∃ c : Circuit σ, value c = p * p ∧ mulCount c = 1) ∧
      ∀ c : Circuit σ, value c = p * p → 1 ≤ mulCount c := by
  obtain ⟨c, hc, hcount⟩ := linear_form_circuit p hp
  have hquad : (p * p).IsHomogeneous 2 := by simpa using hp.mul hp
  constructor
  · refine ⟨Circuit.mul c c, ?_, ?_⟩
    · simp [value, hc]
    · simp [mulCount, hcount]
  · intro d hd
    exact nonzero_quadratic_needs_multiplication (p * p) hquad (mul_ne_zero hne hne) d hd

end

end QuadraticPolarCircuit


/-!
Existence of a maximal totally isotropic subspace for a finite F₂ vector
space with an alternating symmetric bilinear form. Its codimension is half
the polar rank. No enumeration of vectors or subspaces is performed at run
time; finiteness is used only as a classical existence argument.
-/

namespace QuadraticLagrangian

open QuadraticZeroSubspace QuadraticCircuitSize QuadraticPolarCircuit QuadraticPolarAux

noncomputable section


def orth {σ : Type*} (B : Bilin σ) (W : Submodule F (V σ)) : Submodule F (V σ) :=
  LinearMap.BilinForm.orthogonal B W

theorem orth_sup {σ : Type*} (B : Bilin σ) (W S : Submodule F (V σ)) :
    orth B (W ⊔ S) = orth B W ⊓ orth B S := by
  ext x
  change (∀ z ∈ W ⊔ S, B z x = 0) ↔
    (∀ z ∈ W, B z x = 0) ∧ (∀ z ∈ S, B z x = 0)
  constructor
  · intro h
    exact ⟨fun z hz => h z ((show W ≤ W ⊔ S from le_sup_left) hz),
      fun z hz => h z ((show S ≤ W ⊔ S from le_sup_right) hz)⟩
  · rintro ⟨hW, hS⟩ z hz
    obtain ⟨w, hw, s, hs, rfl⟩ := Submodule.mem_sup.mp hz
    simp only [map_add, LinearMap.add_apply, hW w hw, hS s hs, add_zero]

/-- A vector orthogonal to an isotropic space can be adjoined while preserving
isotropy. -/
theorem adjoining_preserves_isotropy {σ : Type*} (B : Bilin σ)
    (hsym : ∀ x y, B x y = B y x) (halt : ∀ x, B x x = 0)
    (W : Submodule F (V σ)) (hW : W ≤ orth B W)
    (v : V σ) (hv : v ∈ orth B W) :
    W ⊔ Submodule.span F {v} ≤ orth B (W ⊔ Submodule.span F {v}) := by
  let S := Submodule.span F {v}
  have hvW : S ≤ orth B W := (Submodule.span_singleton_le_iff_mem v _).mpr hv
  have hWS : W ≤ orth B S := by
    intro w hw
    change ∀ z ∈ S, B z w = 0
    have hspan : S ≤ (B.flip w).ker := by
      apply (Submodule.span_singleton_le_iff_mem v _).mpr
      change B v w = 0
      rw [hsym v w]
      exact hv w hw
    intro z hz
    exact LinearMap.mem_ker.mp (hspan hz)
  have hSS : S ≤ orth B S := by
    intro u hu
    change ∀ z ∈ S, B z u = 0
    have hspan : S ≤ (B.flip u).ker := by
      apply (Submodule.span_singleton_le_iff_mem v _).mpr
      change B v u = 0
      have hker : S ≤ (B v).ker := by
        apply (Submodule.span_singleton_le_iff_mem v _).mpr
        change B v v = 0
        exact halt v
      exact LinearMap.mem_ker.mp (hker hu)
    intro z hz
    exact LinearMap.mem_ker.mp (hspan hz)
  rw [orth_sup]
  exact le_inf (sup_le hW hvW) (sup_le hWS hSS)

/-- A maximal isotropic subspace equals its orthogonal complement and hence
contains the radical. -/
theorem exists_self_orthogonal {σ : Type*} [Fintype σ]
    (B : Bilin σ) (hsym : ∀ x y, B x y = B y x)
    (halt : ∀ x, B x x = 0) :
    ∃ W : Submodule F (V σ), W = orth B W ∧ B.ker ≤ W := by
  classical
  letI : Finite (Submodule F (V σ)) :=
    Finite.of_injective (fun W : Submodule F (V σ) => (W : Set (V σ))) SetLike.coe_injective
  let collection : Set (Submodule F (V σ)) := {W | W ≤ orth B W}
  have hnonempty : collection.Nonempty := ⟨⊥, by change ⊥ ≤ orth B ⊥; exact bot_le⟩
  obtain ⟨W, hmax⟩ := (Set.toFinite collection).exists_maximal hnonempty
  have hW : W ≤ orth B W := hmax.1
  have heq : W = orth B W := by
    apply le_antisymm hW
    intro v hv
    let S := Submodule.span F {v}
    have hU : W ⊔ S ≤ orth B (W ⊔ S) :=
      adjoining_preserves_isotropy B hsym halt W hW v hv
    have hEq : W = W ⊔ S := hmax.eq_of_le hU le_sup_left
    have hvS : v ∈ S := Submodule.subset_span (by simp)
    have hvU : v ∈ W ⊔ S := (show S ≤ W ⊔ S from le_sup_right) hvS
    rw [hEq]
    exact hvU
  refine ⟨W, heq, ?_⟩
  intro v hv
  rw [heq]
  change ∀ w ∈ W, B w v = 0
  intro w _
  rw [hsym w v]
  exact LinearMap.congr_fun (LinearMap.mem_ker.mp hv) w

/-- An alternating polar form of rank 2m has a totally isotropic subspace
of codimension m, even when the form has a radical. -/
theorem exists_isotropic_half_rank {σ : Type*} [Fintype σ]
    (B : Bilin σ) (hsym : ∀ x y, B x y = B y x)
    (halt : ∀ x, B x x = 0) (m : ℕ)
    (hrank : Module.finrank F (LinearMap.range B) = 2 * m) :
    ∃ W : Submodule F (V σ), W ≤ orth B W ∧
      Module.finrank F ((V σ) ⧸ W) = m := by
  obtain ⟨W, heq, hrad⟩ := exists_self_orthogonal B hsym halt
  refine ⟨W, by rw [← heq], ?_⟩
  have horth := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) W
  change Module.finrank F W + Module.finrank F (orth B W) =
    Module.finrank F (V σ) + Module.finrank F ↥(W ⊓ B.ker) at horth
  rw [← heq, inf_eq_right.mpr hrad] at horth
  have hranknull := LinearMap.finrank_range_add_finrank_ker B
  have hquot := W.finrank_quotient_add_finrank
  omega

/-- A homogeneous quadratic has zero constant coefficient. -/
theorem homogeneous_eval_zero {σ : Type*} (q : MvPolynomial σ F)
    (hq : q.IsHomogeneous 2) : MvPolynomial.eval 0 q = 0 := by
  rw [MvPolynomial.eval_zero]
  change MvPolynomial.coeff 0 q = 0
  apply hq.coeff_eq_zero
  simp

theorem polar_symmetric {σ : Type*} (q : MvPolynomial σ F) (B : Bilin σ)
    (hB : IsPolarMap q B) : ∀ x y, B x y = B y x := by
  intro x y
  rw [hB x y, hB y x, add_comm x y]
  ac_rfl

theorem polar_alternating {σ : Type*} (q : MvPolynomial σ F)
    (hq : q.IsHomogeneous 2) (B : Bilin σ) (hB : IsPolarMap q B) :
    ∀ x, B x x = 0 := by
  intro x
  have hx : x + x = (0 : V σ) := by
    funext i
    exact CharTwo.add_self_eq_zero (x i)
  rw [hB x x, hx, homogeneous_eval_zero q hq, zero_add]
  exact CharTwo.add_self_eq_zero _

/-- The polar rank is automatically even. -/
theorem polar_rank_even {σ : Type*} [Fintype σ]
    (q : MvPolynomial σ F) (hq : q.IsHomogeneous 2)
    (B : Bilin σ) (hB : IsPolarMap q B) :
    ∃ m : ℕ, Module.finrank F (LinearMap.range B) = 2 * m := by
  obtain ⟨W, heq, hrad⟩ :=
    exists_self_orthogonal B (polar_symmetric q B hB) (polar_alternating q hq B hB)
  have horth := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) W
  change Module.finrank F W + Module.finrank F (orth B W) =
    Module.finrank F (V σ) + Module.finrank F ↥(W ⊓ B.ker) at horth
  rw [← heq, inf_eq_right.mpr hrad] at horth
  have hranknull := LinearMap.finrank_range_add_finrank_ker B
  have hquot := W.finrank_quotient_add_finrank
  exact ⟨Module.finrank F ((V σ) ⧸ W), by omega⟩

/-- On a totally isotropic space the quadratic evaluation is F₂-linear. -/
def quadraticOnIsotropic {σ : Type*} (q : MvPolynomial σ F) (hq : q.IsHomogeneous 2)
    (B : Bilin σ) (hB : IsPolarMap q B)
    (W : Submodule F (V σ)) (hW : W ≤ orth B W) : W →ₗ[F] F where
  toFun x := MvPolynomial.eval x.val q
  map_add' := by
    intro x y
    change MvPolynomial.eval (x.val + y.val) q =
      MvPolynomial.eval x.val q + MvPolynomial.eval y.val q
    have hzero : B x.val y.val = 0 := hW y.property x.val x.property
    rw [hB x.val y.val] at hzero
    have he : MvPolynomial.eval (x.val + y.val) q +
        (MvPolynomial.eval x.val q + MvPolynomial.eval y.val q) = 0 := by
      simpa only [add_assoc] using hzero
    simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left he
  map_smul' := by
    intro c x
    have htwo : c = 0 ∨ c = 1 := by
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases htwo with rfl | rfl
    · simpa only [RingHom.id_apply, zero_smul, Submodule.coe_zero, zero_mul] using
        homogeneous_eval_zero q hq
    · simp

/-- Every homogeneous quadratic with polar rank 2m vanishes on a subspace
of codimension at most m+1. -/
theorem exists_zero_subspace_plus_one {σ : Type*} [Fintype σ]
    (q : MvPolynomial σ F) (hq : q.IsHomogeneous 2)
    (B : Bilin σ) (hB : IsPolarMap q B) (m : ℕ)
    (hrank : Module.finrank F (LinearMap.range B) = 2 * m) :
    ZeroSubspaceBudget q (m + 1) := by
  classical
  obtain ⟨L, hiso, hcodim⟩ :=
    exists_isotropic_half_rank B (polar_symmetric q B hB)
      (polar_alternating q hq B hB) m hrank
  let f : L →ₗ[F] F := quadraticOnIsotropic q hq B hB L hiso
  let W : Submodule F (V σ) := f.ker.map L.subtype
  have hzero : ∀ x ∈ W, MvPolynomial.eval x q = 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    exact LinearMap.mem_ker.mp hy
  refine ⟨W, ?_, hzero⟩
  change Module.finrank F ((V σ) ⧸ W) ≤ m + 1
  have hmap : Module.finrank F W = Module.finrank F f.ker :=
    L.finrank_map_subtype_eq f.ker
  have hrange : Module.finrank F (LinearMap.range f) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range f)
  have hf := LinearMap.finrank_range_add_finrank_ker f
  have hL := L.finrank_quotient_add_finrank
  have hW := W.finrank_quotient_add_finrank
  omega

/-- Uniform upper bound; the produced tree is a concrete arithmetic circuit. -/
theorem homogeneous_quadratic_tree_upper {σ : Type*} [Fintype σ] [DecidableEq σ]
    (q : MvPolynomial σ F) (hq : q.IsHomogeneous 2)
    (B : Bilin σ) (hB : IsPolarMap q B) (m : ℕ)
    (hrank : Module.finrank F (LinearMap.range B) = 2 * m) :
    ∃ c : ChainCertificateSize.Circuit σ,
      ChainCertificateSize.value c = q ∧ QuadraticCircuitSize.mulCount c ≤ m + 1 :=
  zero_subspace_has_tree q hq (m + 1) (exists_zero_subspace_plus_one q hq B hB m hrank)

/-- A zero subspace at the half-rank budget automatically contains the
radical and has exactly that codimension. -/
theorem half_budget_iff_split {σ : Type*} [Fintype σ] [DecidableEq σ]
    (q : MvPolynomial σ F) (B : Bilin σ) (hB : IsPolarMap q B) (m : ℕ)
    (hrank : Module.finrank F (LinearMap.range B) = 2 * m) :
    ZeroSubspaceBudget q m ↔ SplitModuloRadical q B m := by
  constructor
  · rintro ⟨W, hcodim, hzero⟩
    change Module.finrank F ((V σ) ⧸ W) ≤ m at hcodim
    have hiso : W ≤ orth B W := by
      intro x hx
      change ∀ y ∈ W, B y x = 0
      intro y hy
      rw [hB y x, hzero (y + x) (W.add_mem hy hx), hzero y hy, hzero x hx]
      simp
    have hle : Module.finrank F W ≤ Module.finrank F (orth B W) :=
      Submodule.finrank_mono hiso
    have horth := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) W
    change Module.finrank F W + Module.finrank F (orth B W) =
      Module.finrank F (V σ) + Module.finrank F ↥(W ⊓ B.ker) at horth
    have hranknull := LinearMap.finrank_range_add_finrank_ker B
    have hquot : Module.finrank F ((V σ) ⧸ W) + Module.finrank F W =
        Module.finrank F (V σ) := W.finrank_quotient_add_finrank
    have hdim : Module.finrank F B.ker ≤ Module.finrank F ↥(W ⊓ B.ker) := by omega
    have hrad : B.ker ≤ W :=
      inf_eq_right.mp (Submodule.eq_of_le_of_finrank_le inf_le_right hdim)
    have hcodim_eq : Module.finrank F ((V σ) ⧸ W) = m := by
      have hinf : Module.finrank F ↥(W ⊓ B.ker) ≤ Module.finrank F B.ker :=
        Submodule.finrank_mono (show W ⊓ B.ker ≤ B.ker from inf_le_right)
      omega
    exact ⟨W, hrad, hcodim_eq, hzero⟩
  · rintro ⟨W, hrad, hcodim, hzero⟩
    refine ⟨W, ?_, hzero⟩
    change Module.finrank F ((V σ) ⧸ W) ≤ m
    exact hcodim.le

/-- Nonzero quadratic evaluation on the radical precludes the split case. -/
theorem radical_nonzero_not_split {σ : Type*} [Fintype σ]
    (q : MvPolynomial σ F) (B : Bilin σ) (m : ℕ)
    (v : V σ) (hv : v ∈ B.ker) (hn : MvPolynomial.eval v q ≠ 0) :
    ¬ SplitModuloRadical q B m := by
  rintro ⟨W, hrad, _, hzero⟩
  exact hn (hzero v (hrad hv))

/-- Exact classification of the multiplicative cost of any homogeneous
quadratic over F₂. The upper witness is an arithmetic tree; the lower
bound applies to arbitrary shared DAGs with arbitrary intermediate degree.
The split case is given by the explicit totally singular subspace above. -/
theorem exact_multiplication_classification {σ : Type*} [Fintype σ] [DecidableEq σ]
    (q : MvPolynomial σ F) (hq : q.IsHomogeneous 2)
    (B : Bilin σ) (hB : IsPolarMap q B) :
    ∃ m : ℕ, Module.finrank F (LinearMap.range B) = 2 * m ∧
      ((SplitModuloRadical q B m ∧
        (∃ c : ChainCertificateSize.Circuit σ,
          ChainCertificateSize.value c = q ∧ QuadraticCircuitSize.mulCount c = m) ∧
        (∀ N gates values, QuadraticCircuitTrace.Valid N gates values →
          ∀ i, i < N → values i = q →
            m ≤ (QuadraticCircuitTrace.multiplicationGates N gates).card)) ∨
       (¬ SplitModuloRadical q B m ∧
        (∃ c : ChainCertificateSize.Circuit σ,
          ChainCertificateSize.value c = q ∧ QuadraticCircuitSize.mulCount c = m + 1) ∧
        (∀ N gates values, QuadraticCircuitTrace.Valid N gates values →
          ∀ i, i < N → values i = q →
            m + 1 ≤ (QuadraticCircuitTrace.multiplicationGates N gates).card))) := by
  classical
  obtain ⟨m, hrank⟩ := polar_rank_even q hq B hB
  refine ⟨m, hrank, ?_⟩
  by_cases hsplit : SplitModuloRadical q B m
  · left
    refine ⟨hsplit, ?_, ?_⟩
    · obtain ⟨c, hc, hcount⟩ := zero_subspace_has_tree q hq m
        ((half_budget_iff_split q B hB m hrank).mpr hsplit)
      have hp := tree_quadratic_product_budget c
      rw [hc, show QuadraticHomogeneous.π₂ q = q from
        MvPolynomial.homogeneousComponent_eq_self hq] at hp
      have hlower := product_budget_polar_rank_le q B hB (QuadraticCircuitSize.mulCount c) hp
      rw [hrank] at hlower
      exact ⟨c, hc, by omega⟩
    · intro N gates values hvalid i hi hout
      have hlower := dag_polar_rank_le q hq B hB N gates values hvalid i hi hout
      rw [hrank] at hlower
      omega
  · right
    refine ⟨hsplit, ?_, ?_⟩
    · obtain ⟨c, hc, hcount⟩ := homogeneous_quadratic_tree_upper q hq B hB m hrank
      have hnot : ¬ QuadraticCircuitSize.mulCount c ≤ m := by
        intro ht
        have hz := (tree_budget_iff_zero_subspace q hq m).mp ⟨c, hc, ht⟩
        exact hsplit ((half_budget_iff_split q B hB m hrank).mp hz)
      exact ⟨c, hc, by omega⟩
    · intro N gates values hvalid i hi hout
      have hz := dag_implies_zero_subspace q hq N gates values hvalid i hi hout
      by_contra hn
      have hcount : (QuadraticCircuitTrace.multiplicationGates N gates).card ≤ m := by omega
      obtain ⟨W, hcodim, hzero⟩ := hz
      have hb : ZeroSubspaceBudget q m := ⟨W, hcodim.trans hcount, hzero⟩
      exact hsplit ((half_budget_iff_split q B hB m hrank).mp hb)

/-- Every homogeneous F₂ quadratic has a unique bilinear polar map with
the standard evaluation identity. -/
theorem exists_unique_polar {σ : Type*} [Fintype σ] [DecidableEq σ]
    (q : MvPolynomial σ F) (hq : q.IsHomogeneous 2) :
    ∃! B : Bilin σ, IsPolarMap q B := by
  classical
  have hzero : ∀ x ∈ (⊥ : Submodule F (V σ)), MvPolynomial.eval x q = 0 := by
    intro x hx
    have hx0 : x = 0 := by simpa only [Submodule.mem_bot] using hx
    rw [hx0]
    exact homogeneous_eval_zero q hq
  obtain ⟨a, b, ha, hb, hab⟩ :=
    decomposition_of_zero_subspace q hq (⊥ : Submodule F (V σ)) hzero
  let d := Module.finrank F ((V σ) ⧸ (⊥ : Submodule F (V σ)))
  have hexa : ∀ i : Fin d, ∃ l : V σ →ₗ[F] F,
      ∀ x, MvPolynomial.eval x (a i) = l x := by
    intro i
    exact QuadraticCircuitTrace.homogeneous_one_evaluation_linear (a i) (ha i)
  have hexb : ∀ i : Fin d, ∃ l : V σ →ₗ[F] F,
      ∀ x, MvPolynomial.eval x (b i) = l x := by
    intro i
    exact QuadraticCircuitTrace.homogeneous_one_evaluation_linear (b i) (hb i)
  choose la hla using hexa
  choose lb hlb using hexb
  let factors := List.ofFn (fun i : Fin d => (la i, lb i))
  have hfun : ∀ x, MvPolynomial.eval x q = sumProductQuadratic factors x := by
    intro x
    rw [hab, MvPolynomial.eval_sum]
    simp [sumProductQuadratic, factors, List.map_ofFn, List.sum_ofFn,
      productQuadratic, MvPolynomial.eval_mul, hla, hlb]
    rfl
  refine ⟨sumProductPolarMap factors, ?_, ?_⟩
  · intro x y
    rw [sumProductPolarMap_apply_eq_polarization, ← hfun, ← hfun, ← hfun]
  · intro B hB
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rw [hB x y, sumProductPolarMap_apply_eq_polarization, ← hfun, ← hfun, ← hfun]

/-- The uniquely determined bilinear polarization of a homogeneous
quadratic; the choice affects no mathematical result. -/
def canonicalPolar {σ : Type*} [Fintype σ] [DecidableEq σ]
    (q : MvPolynomial σ F) (hq : q.IsHomogeneous 2) : Bilin σ :=
  Classical.choose (exists_unique_polar q hq).exists

theorem canonicalPolar_spec {σ : Type*} [Fintype σ] [DecidableEq σ]
    (q : MvPolynomial σ F) (hq : q.IsHomogeneous 2) :
    IsPolarMap q (canonicalPolar q hq) :=
  Classical.choose_spec (exists_unique_polar q hq).exists

/-- Full classification without assuming the polar map as extra input. -/
theorem canonical_multiplication_classification {σ : Type*}
    [Fintype σ] [DecidableEq σ] (q : MvPolynomial σ F) (hq : q.IsHomogeneous 2) :
    ∃ m : ℕ, Module.finrank F (LinearMap.range (canonicalPolar q hq)) = 2 * m ∧
      ((SplitModuloRadical q (canonicalPolar q hq) m ∧
        (∃ c : ChainCertificateSize.Circuit σ,
          ChainCertificateSize.value c = q ∧ QuadraticCircuitSize.mulCount c = m) ∧
        (∀ N gates values, QuadraticCircuitTrace.Valid N gates values →
          ∀ i, i < N → values i = q →
            m ≤ (QuadraticCircuitTrace.multiplicationGates N gates).card)) ∨
       (¬ SplitModuloRadical q (canonicalPolar q hq) m ∧
        (∃ c : ChainCertificateSize.Circuit σ,
          ChainCertificateSize.value c = q ∧ QuadraticCircuitSize.mulCount c = m + 1) ∧
        (∀ N gates values, QuadraticCircuitTrace.Valid N gates values →
          ∀ i, i < N → values i = q →
            m + 1 ≤ (QuadraticCircuitTrace.multiplicationGates N gates).card))) :=
  exact_multiplication_classification q hq (canonicalPolar q hq) (canonicalPolar_spec q hq)

theorem split_radical_vanishes {σ : Type*} [Fintype σ]
    (q : MvPolynomial σ F) (B : Bilin σ) (m : ℕ)
    (hsplit : SplitModuloRadical q B m) : RadicalVanish q B := by
  obtain ⟨W, hrad, _, hzero⟩ := hsplit
  exact fun v hv => hzero v (hrad hv)

/-- The three requested cases: a nonzero radical value costs m+1 gates;
a vanishing radical costs m in the split case and m+1 otherwise. -/
theorem canonical_three_case_exact_cost {σ : Type*}
    [Fintype σ] [DecidableEq σ] (q : MvPolynomial σ F) (hq : q.IsHomogeneous 2) :
    ∃ m : ℕ, Module.finrank F (LinearMap.range (canonicalPolar q hq)) = 2 * m ∧
      ((¬ RadicalVanish q (canonicalPolar q hq) ∧ ExactCost q (m + 1)) ∨
       (RadicalVanish q (canonicalPolar q hq) ∧
         SplitModuloRadical q (canonicalPolar q hq) m ∧ ExactCost q m) ∨
       (RadicalVanish q (canonicalPolar q hq) ∧
         ¬ SplitModuloRadical q (canonicalPolar q hq) m ∧ ExactCost q (m + 1))) := by
  classical
  obtain ⟨m, hrank, hclass⟩ := canonical_multiplication_classification q hq
  refine ⟨m, hrank, ?_⟩
  rcases hclass with ⟨hsplit, hupper, hlower⟩ | ⟨hnot, hupper, hlower⟩
  · exact Or.inr (Or.inl ⟨split_radical_vanishes q _ m hsplit, hsplit, hupper, hlower⟩)
  · by_cases hrad : RadicalVanish q (canonicalPolar q hq)
    · exact Or.inr (Or.inr ⟨hrad, hnot, hupper, hlower⟩)
    · exact Or.inl ⟨hrad, hupper, hlower⟩

end

end QuadraticLagrangian

open QuadraticLagrangian QuadraticPolarCircuit

theorem solution {σ : Type*} [Fintype σ] [DecidableEq σ]
    (q : MvPolynomial σ (ZMod 2)) (hq : q.IsHomogeneous 2) :
    (∃! B : Bilin σ, IsPolarMap q B) ∧
    (∀ B : Bilin σ, IsPolarMap q B →
      ∃ m : ℕ, Module.finrank (ZMod 2) (LinearMap.range B) = 2 * m ∧
        ((¬ RadicalVanish q B ∧ ExactCost q (m + 1)) ∨
         (RadicalVanish q B ∧ SplitModuloRadical q B m ∧ ExactCost q m) ∨
         (RadicalVanish q B ∧ ¬ SplitModuloRadical q B m ∧ ExactCost q (m + 1)))) := by
  classical
  refine ⟨exists_unique_polar q hq, ?_⟩
  intro B hB
  obtain ⟨m, hrank, hclass⟩ := exact_multiplication_classification q hq B hB
  refine ⟨m, hrank, ?_⟩
  rcases hclass with ⟨hsplit, hupper, hlower⟩ | ⟨hnot, hupper, hlower⟩
  · exact Or.inr (Or.inl ⟨split_radical_vanishes q B m hsplit, hsplit, hupper, hlower⟩)
  · by_cases hrad : RadicalVanish q B
    · exact Or.inr (Or.inr ⟨hrad, hnot, hupper, hlower⟩)
    · exact Or.inl ⟨hrad, hupper, hlower⟩
