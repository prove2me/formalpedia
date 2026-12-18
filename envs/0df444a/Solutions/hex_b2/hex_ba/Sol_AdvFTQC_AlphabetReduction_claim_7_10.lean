-- Prove2me | solution 1 for AdvFTQC.AlphabetReduction.claim_7_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:32:09.788031+00:00
-- url     : https://prove2.me/submissions/f75410ab-b336-48fb-8b8f-ad45fc1d52a6

import Mathlib
import Definitions.hex_b7.hex_3e.Def_AdvFTQC_AlphabetReduction_SmoothMending

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

open scoped BigOperators Matrix

open AdvFTQC.Gadgets AdvFTQC.AlphabetReduction

namespace C710

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma exp_mod (a p : ℕ) (hp : p ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * ((a % p : ℕ) : ℂ) / (p : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ)) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have h3 : a % p + p * (a / p) = a := Nat.mod_add_div a p
  have h4 : (((a % p : ℕ) : ℂ)) + (p : ℂ) * ((a / p : ℕ) : ℂ) = (a : ℂ) := by exact_mod_cast h3
  have h5 : 2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ) =
      2 * Real.pi * Complex.I * ((a % p : ℕ) : ℂ) / (p : ℂ) +
        ((a / p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [← h4]
    field_simp
  rw [h5, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma traceChar_add (x y : F) : traceChar F (x + y) = traceChar F x * traceChar F y := by
  letI := ZMod.algebra F (ringChar F)
  haveI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  unfold traceChar
  rw [map_add, ZMod.val_add, exp_mod _ _ (Fact.out : (ringChar F).Prime).ne_zero,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma traceChar_zero : traceChar F 0 = 1 := by
  unfold traceChar
  simp

lemma traceChar_mul_neg (x : F) : traceChar F x * traceChar F (-x) = 1 := by
  rw [← traceChar_add, add_neg_cancel, traceChar_zero]

lemma norm_traceChar (x : F) : ‖traceChar F x‖ = 1 := by
  letI := ZMod.algebra F (ringChar F)
  unfold traceChar
  set v := (Algebra.trace (ZMod (ringChar F)) F x).val
  have heq : 2 * ↑Real.pi * Complex.I * (v : ℂ) / (ringChar F : ℂ) =
      (((2 * Real.pi * v / ringChar F : ℝ)) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

lemma star_traceChar (x : F) : star (traceChar F x) = traceChar F (-x) := by
  have h1 : traceChar F x * star (traceChar F x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_traceChar]
    simp
  have h2 := traceChar_mul_neg x
  have hne : traceChar F x ≠ 0 := by
    intro h
    have := norm_traceChar x
    rw [h, norm_zero] at this
    exact zero_ne_one this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

lemma traceChar_nontrivial (c : F) (hc : c ≠ 0) : ∃ t, traceChar F (c * t) ≠ 1 := by
  letI := ZMod.algebra F (ringChar F)
  haveI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  obtain ⟨t, ht⟩ := FiniteField.trace_to_zmod_nondegenerate F hc
  refine ⟨t, ?_⟩
  unfold traceChar
  intro h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨m, hm⟩ := h1
  set v := (Algebra.trace (ZMod (ringChar F)) F (c * t)).val with hv
  set p := ringChar F
  have hvpos : 0 < v := by
    rw [hv]
    exact Nat.pos_of_ne_zero (fun h => ht ((ZMod.val_eq_zero _).mp h))
  have hvlt : v < p := ZMod.val_lt _
  have hp : (p : ℂ) ≠ 0 := by
    have := (Fact.out : p.Prime).pos
    exact_mod_cast this.ne'
  have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hm' : (v : ℂ) = m * p := by
    have h1 : (2 * Real.pi * Complex.I) * ((v : ℂ) / p) = (2 * Real.pi * Complex.I) * m := by
      rw [← mul_div_assoc]
      rw [hm]
      ring
    have h2 := mul_left_cancel₀ hπ h1
    rw [div_eq_iff hp] at h2
    exact h2
  have hm'' : (v : ℤ) = m * p := by exact_mod_cast hm'
  have hm0 : 0 < m := by
    have : (0 : ℤ) < m * p := by rw [← hm'']; exact_mod_cast hvpos
    have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    exact pos_of_mul_pos_left this hp0.le
  have : (p : ℤ) ≤ v := by
    rw [hm'']
    have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    nlinarith
  have : p ≤ v := by exact_mod_cast this
  omega

lemma sum_traceChar (c : F) :
    ∑ t : F, traceChar F (c * t) = if c = 0 then (Fintype.card F : ℂ) else 0 := by
  split_ifs with hc
  · subst hc
    simp [traceChar_zero]
  · obtain ⟨t0, ht0⟩ := traceChar_nontrivial c hc
    set S := ∑ t : F, traceChar F (c * t)
    have h1 : traceChar F (c * t0) * S = S := by
      rw [Finset.mul_sum]
      have : ∀ t, traceChar F (c * t0) * traceChar F (c * t) = traceChar F (c * (t0 + t)) := by
        intro t
        rw [← traceChar_add, mul_add]
      simp only [this]
      exact Equiv.sum_comp (Equiv.addLeft t0) (fun t => traceChar F (c * t))
    have h2 : (traceChar F (c * t0) - 1) * S = 0 := by rw [sub_mul, h1, one_mul, sub_self]
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd (sub_eq_zero.mp h) ht0
    · exact h

lemma traceChar_sum {ι : Type} (s : Finset ι) (f : ι → F) :
    traceChar F (∑ i ∈ s, f i) = ∏ i ∈ s, traceChar F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [traceChar_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, traceChar_add, ih]

lemma sum_traceChar_dot {X : Type} [Fintype X] [DecidableEq X] (c : X → F) :
    ∑ x : X → F, traceChar F (c ⬝ᵥ x) =
      if c = 0 then (Fintype.card F : ℂ) ^ Fintype.card X else 0 := by
  have h1 : ∀ x : X → F, traceChar F (c ⬝ᵥ x) = ∏ v, traceChar F (c v * x v) := by
    intro x
    rw [dotProduct, traceChar_sum]
  simp only [h1]
  rw [← Fintype.prod_sum (fun v t => traceChar F (c v * t))]
  simp only [sum_traceChar]
  split_ifs with hc
  · subst hc
    simp
  · obtain ⟨v, hv⟩ : ∃ v, c v ≠ 0 := by
      by_contra h
      push Not at h
      exact hc (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)

section Paulis

variable {X : Type} [Fintype X] [DecidableEq X]

lemma pauli_apply (a b y x : X → F) :
    pauli a b y x = if y = x + a then traceChar F (b ⬝ᵥ x) else 0 := rfl

lemma trace_pauli (a b a' b' : X → F) :
    Matrix.trace ((pauli a b)ᴴ * pauli a' b') =
      if (a, b) = (a', b') then (Fintype.card F : ℂ) ^ Fintype.card X else 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, pauli_apply]
  have h1 : ∀ x : X → F, (∑ y : X → F, star (if y = x + a then traceChar F (b ⬝ᵥ x) else 0) *
      (if y = x + a' then traceChar F (b' ⬝ᵥ x) else 0)) =
        if a = a' then traceChar F ((b' - b) ⬝ᵥ x) else 0 := by
    intro x
    rw [Finset.sum_eq_single (x + a)]
    · rw [if_pos rfl]
      by_cases haa : a = a'
      · subst haa
        rw [if_pos rfl, if_pos rfl, star_traceChar, ← traceChar_add, sub_dotProduct]
        congr 1
        ring
      · rw [if_neg (fun h => haa (add_left_cancel h)), if_neg haa, mul_zero]
    · intro y _ hy
      rw [if_neg hy, star_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [h1]
  by_cases haa : a = a'
  · subst haa
    rw [Finset.sum_congr rfl (fun x _ => if_pos rfl), sum_traceChar_dot]
    by_cases hbb : b = b'
    · subst hbb
      simp
    · rw [if_neg (sub_ne_zero.mpr (Ne.symm hbb)),
        if_neg (fun h => hbb (Prod.mk.inj h).2)]
  · simp only [if_neg haa, Finset.sum_const_zero]
    rw [if_neg (fun h => haa (Prod.mk.inj h).1)]

lemma pauli_linearIndependent :
    LinearIndependent ℂ (fun P : (X → F) × (X → F) => pauli P.1 P.2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg Q
  have h := congrArg (fun M => Matrix.trace ((pauli Q.1 Q.2)ᴴ * M)) hg
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, trace_pauli,
    Matrix.mul_zero, Matrix.trace_zero, smul_eq_mul] at h
  rw [Finset.sum_eq_single Q] at h
  · rw [if_pos rfl] at h
    have hq : ((Fintype.card F : ℂ) ^ Fintype.card X) ≠ 0 := by
      apply pow_ne_zero
      exact_mod_cast Fintype.card_ne_zero
    exact (mul_eq_zero.mp h).resolve_right hq
  · intro P _ hP
    rw [if_neg (fun h => hP (Prod.ext (Prod.mk.inj h).1.symm (Prod.mk.inj h).2.symm)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The Pauli basis of the operator space. -/
noncomputable def bOp : Module.Basis ((X → F) × (X → F)) ℂ (Op F X) :=
  basisOfLinearIndependentOfCardEqFinrank pauli_linearIndependent (by
    rw [Module.finrank_matrix, Fintype.card_prod, Module.finrank_self, mul_one])

lemma bOp_apply (P : (X → F) × (X → F)) : (bOp P : Op F X) = pauli P.1 P.2 := by
  simp [bOp]

lemma pauliSup_apply (a b a' b' : X → F) (ρ : Op F X) :
    pauliSup a b a' b' ρ = pauli a b * (ρ * pauli a' b') := rfl

lemma mul_single_mul (A B : Op F X) (x y z w : X → F) :
    (A * (Matrix.single x y (1 : ℂ) * B)) z w = A z x * B y w := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · congr 1
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · simp [Matrix.single_apply]
    · intro c _ hc
      simp [Matrix.single_apply, Ne.symm hc]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    rw [Matrix.mul_apply, Finset.sum_eq_zero, mul_zero]
    intro d _
    simp [Matrix.single_apply, Ne.symm hc]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma pauliSup_linearIndependent :
    LinearIndependent ℂ (fun P : ((X → F) × (X → F)) × ((X → F) × (X → F)) =>
      pauliSup P.1.1 P.1.2 P.2.1 P.2.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg PP
  have key : ∀ x y z w : X → F, ∑ P : ((X → F) × (X → F)) × ((X → F) × (X → F)),
      g P * (pauli P.1.1 P.1.2 z x * pauli P.2.1 P.2.2 y w) = 0 := by
    intro x y z w
    have := congrArg (fun O : SupOp F X X => O (Matrix.single x y 1) z w) hg
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, pauliSup_apply,
      Matrix.sum_apply, Matrix.smul_apply, LinearMap.zero_apply, Matrix.zero_apply,
      smul_eq_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [mul_single_mul]
  have step1 : ∀ z x : X → F, ∀ P' : (X → F) × (X → F),
      ∑ P : (X → F) × (X → F), g (P, P') * pauli P.1 P.2 z x = 0 := by
    intro z x
    have hmat : ∑ P' : (X → F) × (X → F),
        (∑ P : (X → F) × (X → F), g (P, P') * pauli P.1 P.2 z x) • pauli P'.1 P'.2 = 0 := by
      ext y w
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      calc ∑ P' : (X → F) × (X → F), (∑ P : (X → F) × (X → F), g (P, P') * pauli P.1 P.2 z x) *
            pauli P'.1 P'.2 y w
          = ∑ P' : (X → F) × (X → F), ∑ P : (X → F) × (X → F),
              g (P, P') * (pauli P.1 P.2 z x * pauli P'.1 P'.2 y w) := by
            refine Finset.sum_congr rfl (fun P' _ => ?_)
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun P _ => ?_)
            ring
        _ = ∑ P : (X → F) × (X → F), ∑ P' : (X → F) × (X → F),
              g (P, P') * (pauli P.1 P.2 z x * pauli P'.1 P'.2 y w) := Finset.sum_comm
        _ = 0 := by
            have key2 := key x y z w
            rw [Fintype.sum_prod_type] at key2
            exact key2
    exact Fintype.linearIndependent_iff.mp pauli_linearIndependent _ hmat
  have step2 : ∀ P' : (X → F) × (X → F), ∑ P : (X → F) × (X → F), g (P, P') • pauli P.1 P.2 = 0 := by
    intro P'
    ext z x
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    exact step1 z x P'
  exact Fintype.linearIndependent_iff.mp pauli_linearIndependent _ (step2 PP.2) PP.1

/-- The Pauli basis of the superoperator space. -/
noncomputable def bSup :
    Module.Basis (((X → F) × (X → F)) × ((X → F) × (X → F))) ℂ (SupOp F X X) :=
  basisOfLinearIndependentOfCardEqFinrank pauliSup_linearIndependent (by
    have h1 : Module.finrank ℂ (Op F X) = Fintype.card (X → F) * Fintype.card (X → F) := by
      rw [Module.finrank_matrix, Module.finrank_self, mul_one]
    rw [Module.finrank_linearMap ℂ ℂ (Op F X) (Op F X), h1, Fintype.card_prod, Fintype.card_prod])

lemma bSup_apply (P : ((X → F) × (X → F)) × ((X → F) × (X → F))) :
    (bSup P : SupOp F X X) = pauliSup P.1.1 P.1.2 P.2.1 P.2.2 := by
  simp [bSup]

end Paulis

open Classical in
lemma supp_formula {V ι Y : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι] [DecidableEq ι]
    [Fintype Y] [DecidableEq Y]
    (b : Module.Basis ι ℂ V) (σ : ι → Finset Y) (SuppIn : V → Finset Y → Prop)
    (hS : ∀ v S, SuppIn v S ↔ v ∈ Submodule.span ℂ (b '' {P | σ P ⊆ S}))
    (v : V) (α : ι → ℂ) (hv : v = ∑ P, α P • b P) :
    (Finset.univ.filter fun y => ∀ S, SuppIn v S → y ∈ S) =
      (Finset.univ.filter fun P => α P ≠ 0).biUnion σ := by
  have hrepr : ∀ P, b.repr v P = α P := by
    intro P
    rw [hv, map_sum]
    simp [Finsupp.single_apply]
  have key : ∀ S, SuppIn v S ↔ (Finset.univ.filter fun P => α P ≠ 0).biUnion σ ⊆ S := by
    intro S
    rw [hS, Module.Basis.mem_span_image]
    constructor
    · intro h y hy
      rw [Finset.mem_biUnion] at hy
      obtain ⟨P, hP, hyP⟩ := hy
      have hmem : P ∈ (b.repr v).support := by
        rw [Finsupp.mem_support_iff, hrepr]
        simpa using hP
      exact (h hmem) hyP
    · intro h P hP
      have hα : α P ≠ 0 := by
        rw [← hrepr]
        exact Finsupp.mem_support_iff.mp hP
      intro y hy
      exact h (Finset.mem_biUnion.mpr ⟨P, by simpa using hα, hy⟩)
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact h _ ((key _).mpr (subset_refl _))
  · intro hy S hS'
    exact (key S).mp hS' hy

section Support

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The support of a Pauli `X^a Z^b`. -/
def σOp (P : (X → F) × (X → F)) : Finset X := Finset.univ.filter fun x => P.1 x ≠ 0 ∨ P.2 x ≠ 0

/-- Restriction to `S`. -/
def res (S : Finset X) (a : X → F) : ↥S → F := fun s => a s

/-- Extension by zero from `S`. -/
def ext0 (S : Finset X) (a : ↥S → F) : X → F := fun x => if h : x ∈ S then a ⟨x, h⟩ else 0

lemma res_ext0 (S : Finset X) (a : ↥S → F) : res S (ext0 S a) = a := by
  funext s
  simp [res, ext0, s.2]

lemma ext0_out (S : Finset X) (a : ↥S → F) (x : X) (hx : x ∉ S) : ext0 S a x = 0 := by
  simp [ext0, hx]

lemma σOp_ext0 (S : Finset X) (a b : ↥S → F) : σOp (ext0 S a, ext0 S b) ⊆ S := by
  intro x hx
  simp only [σOp, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  by_contra hxS
  rw [ext0_out S a x hxS, ext0_out S b x hxS] at hx
  simp at hx

lemma dot_res (S : Finset X) (b y : X → F) (hb : ∀ x, x ∉ S → b x = 0) :
    b ⬝ᵥ y = res S b ⬝ᵥ res S y := by
  unfold dotProduct res
  rw [Finset.sum_coe_sort S (fun x => b x * y x)]
  symm
  apply Finset.sum_subset (Finset.subset_univ S)
  intro x _ hx
  rw [hb x hx, zero_mul]

lemma pauli_split (S : Finset X) (a b : X → F) (hab : σOp (a, b) ⊆ S) :
    pauli a b = splitOp S (pauli (res S a) (res S b)) 1 := by
  have ha : ∀ x, x ∉ S → a x = 0 := by
    intro x hx
    by_contra h
    exact hx (hab (by simp [σOp, h]))
  have hb : ∀ x, x ∉ S → b x = 0 := by
    intro x hx
    by_contra h
    exact hx (hab (by simp [σOp, h]))
  ext y y'
  simp only [pauli_apply, splitOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = y' + a
  · have h1 : (fun s : ↥S => y s) = (fun s : ↥S => y' s) + res S a := by
      funext s
      simp [h, res]
    have h2 : (fun s : {x // x ∉ S} => y s) = fun s : {x // x ∉ S} => y' s := by
      funext s
      rw [h]
      simp [ha s s.2]
    rw [if_pos h, dot_res S b y' hb]
    rw [if_pos h1, if_pos h2, mul_one]
    rfl
  · rw [if_neg h]
    by_cases h1 : (fun s : ↥S => y s) = (fun s : ↥S => y' s) + res S a
    · have h2 : ¬ (fun s : {x // x ∉ S} => y s) = fun s : {x // x ∉ S} => y' s := by
        intro h2
        apply h
        funext x
        by_cases hx : x ∈ S
        · have := congrFun h1 ⟨x, hx⟩
          simpa [res] using this
        · have := congrFun h2 ⟨x, hx⟩
          simp only at this
          simp [this, ha x hx]
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

/-- `A ↦ A ⊗ I` on the qudits outside `S`. -/
noncomputable def splitL (S : Finset X) : Op F ↥S →ₗ[ℂ] Op F X where
  toFun A := splitOp S A 1
  map_add' A A' := by
    ext y y'
    simp [splitOp, add_mul]
  map_smul' c A := by
    ext y y'
    simp [splitOp, mul_assoc]

lemma opSuppIn_iff (S : Finset X) (v : Op F X) :
    OpSuppIn v S ↔ v ∈ Submodule.span ℂ ((bOp : Module.Basis _ ℂ (Op F X)) '' {P | σOp P ⊆ S}) := by
  constructor
  · rintro ⟨AS, rfl⟩
    rw [← (bOp : Module.Basis _ ℂ (Op F ↥S)).sum_repr AS]
    have : splitOp S (∑ Q, ((bOp : Module.Basis _ ℂ (Op F ↥S)).repr AS Q) •
        (bOp : Module.Basis _ ℂ (Op F ↥S)) Q) 1 =
        splitL S (∑ Q, ((bOp : Module.Basis _ ℂ (Op F ↥S)).repr AS Q) •
          (bOp : Module.Basis _ ℂ (Op F ↥S)) Q) := rfl
    rw [this, map_sum]
    apply Submodule.sum_mem
    intro Q _
    rw [map_smul]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨(ext0 S Q.1, ext0 S Q.2), σOp_ext0 S Q.1 Q.2, ?_⟩
    rw [bOp_apply, bOp_apply, pauli_split S _ _ (σOp_ext0 S Q.1 Q.2), res_ext0, res_ext0]
    rfl
  · intro hv
    have hle : Submodule.span ℂ ((bOp : Module.Basis _ ℂ (Op F X)) '' {P | σOp P ⊆ S}) ≤
        LinearMap.range (splitL (F := F) S) := by
      rw [Submodule.span_le]
      rintro w ⟨P, hP, rfl⟩
      rw [bOp_apply, pauli_split S P.1 P.2 hP]
      exact ⟨_, rfl⟩
    obtain ⟨AS, hAS⟩ := hle hv
    exact ⟨AS, hAS.symm⟩

lemma splitOp_mul (S : Finset X) (A A' : Op F ↥S) (B B' : Op F {x // x ∉ S}) :
    splitOp S A B * splitOp S A' B' = splitOp S (A * A') (B * B') := by
  ext y y''
  simp only [Matrix.mul_apply, splitOp, Matrix.of_apply]
  rw [Finset.sum_mul_sum]
  rw [← (Equiv.piEquivPiSubtypeProd (fun x : X => x ∈ S) (fun _ => F)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun zS _ => Finset.sum_congr rfl (fun zSc _ => ?_))
  simp only [Equiv.piEquivPiSubtypeProd_symm_apply]
  have e1 : (fun s : ↥S => (fun x : X => if h : x ∈ S then zS ⟨x, h⟩ else zSc ⟨x, h⟩) (s : X)) = zS := by
    funext s
    simp [s.2]
  have e2 : (fun s : {x // x ∉ S} =>
      (fun x : X => if h : x ∈ S then zS ⟨x, h⟩ else zSc ⟨x, h⟩) (s : X)) = zSc := by
    funext s
    simp [s.2]
  simp only [e1, e2]
  ring

/-- `A ↦ A ⊗ B` for a fixed `B`. -/
noncomputable def splitLB (S : Finset X) (B : Op F {x // x ∉ S}) : Op F ↥S →ₗ[ℂ] Op F X where
  toFun A := splitOp S A B
  map_add' A A' := by
    ext y y'
    simp [splitOp, add_mul]
  map_smul' c A := by
    ext y y'
    simp [splitOp, mul_assoc]

/-- The support of a Pauli superoperator. -/
def σSup (P : ((X → F) × (X → F)) × ((X → F) × (X → F))) : Finset X := σOp P.1 ∪ σOp P.2

lemma pauliSup_split (S : Finset X) (P : ((X → F) × (X → F)) × ((X → F) × (X → F)))
    (hP : σSup P ⊆ S) (A : Op F ↥S) (B : Op F {x // x ∉ S}) :
    pauliSup P.1.1 P.1.2 P.2.1 P.2.2 (splitOp S A B) =
      splitOp S (pauliSup (res S P.1.1) (res S P.1.2) (res S P.2.1) (res S P.2.2) A) B := by
  have h1 : σOp P.1 ⊆ S := fun x hx => hP (Finset.mem_union_left _ hx)
  have h2 : σOp P.2 ⊆ S := fun x hx => hP (Finset.mem_union_right _ hx)
  rw [pauliSup_apply, pauliSup_apply, pauli_split S P.1.1 P.1.2 h1, pauli_split S P.2.1 P.2.2 h2,
    splitOp_mul, splitOp_mul, Matrix.mul_one, Matrix.one_mul]

lemma span_splitOp (S : Finset X) :
    Submodule.span ℂ {M : Op F X | ∃ A B, M = splitOp S A B} = ⊤ := by
  rw [eq_top_iff]
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  apply Submodule.sum_mem
  intro y _
  apply Submodule.sum_mem
  intro y' _
  have hsingle : Matrix.single y y' (M y y') = M y y' • (Matrix.single y y' (1 : ℂ)) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hsingle]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨Matrix.single (fun s : ↥S => y s) (fun s : ↥S => y' s) 1,
    Matrix.single (fun s : {x // x ∉ S} => y s) (fun s : {x // x ∉ S} => y' s) 1, ?_⟩
  ext z z'
  simp only [splitOp, Matrix.of_apply, Matrix.single_apply]
  by_cases hz : y = z ∧ y' = z'
  · obtain ⟨rfl, rfl⟩ := hz
    simp
  · rw [if_neg hz]
    symm
    by_cases hS : ((fun s : ↥S => y s) = (fun s : ↥S => z s) ∧
        (fun s : ↥S => y' s) = (fun s : ↥S => z' s))
    · have hSc : ¬ ((fun s : {x // x ∉ S} => y s) = (fun s : {x // x ∉ S} => z s) ∧
          (fun s : {x // x ∉ S} => y' s) = (fun s : {x // x ∉ S} => z' s)) := by
        rintro ⟨h3, h4⟩
        apply hz
        constructor
        · funext x
          by_cases hx : x ∈ S
          · exact congrFun hS.1 ⟨x, hx⟩
          · exact congrFun h3 ⟨x, hx⟩
        · funext x
          by_cases hx : x ∈ S
          · exact congrFun hS.2 ⟨x, hx⟩
          · exact congrFun h4 ⟨x, hx⟩
      rw [if_neg hSc, mul_zero]
    · rw [if_neg hS, zero_mul]

/-- The superoperators supported in `S`. -/
def supInSub (S : Finset X) : Submodule ℂ (SupOp F X X) where
  carrier := {O | SupSuppIn O S}
  zero_mem' := ⟨0, fun A B => by
    show (0 : SupOp F X X) (splitOp S A B) = splitOp S ((0 : SupOp F ↥S ↥S) A) B
    rw [LinearMap.zero_apply, LinearMap.zero_apply]
    exact ((splitLB S B).map_zero).symm⟩
  add_mem' := by
    rintro O₁ O₂ ⟨OS₁, h₁⟩ ⟨OS₂, h₂⟩
    refine ⟨OS₁ + OS₂, fun A B => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, h₁, h₂]
    exact ((splitLB S B).map_add (OS₁ A) (OS₂ A)).symm
  smul_mem' := by
    rintro c O ⟨OS, h⟩
    refine ⟨c • OS, fun A B => ?_⟩
    rw [LinearMap.smul_apply, LinearMap.smul_apply, h]
    exact ((splitLB S B).map_smul c (OS A)).symm

lemma supSuppIn_iff (S : Finset X) (O : SupOp F X X) :
    SupSuppIn O S ↔
      O ∈ Submodule.span ℂ ((bSup : Module.Basis _ ℂ (SupOp F X X)) '' {P | σSup P ⊆ S}) := by
  constructor
  · rintro ⟨OS, hOS⟩
    set c := (bSup : Module.Basis _ ℂ (SupOp F ↥S ↥S)).repr OS with hc
    set O' : SupOp F X X := ∑ Q, c Q • pauliSup (ext0 S Q.1.1) (ext0 S Q.1.2)
      (ext0 S Q.2.1) (ext0 S Q.2.2) with hO'
    have hσ : ∀ Q : ((↥S → F) × (↥S → F)) × ((↥S → F) × (↥S → F)),
        σSup ((ext0 S Q.1.1, ext0 S Q.1.2), (ext0 S Q.2.1, ext0 S Q.2.2)) ⊆ S := by
      intro Q
      exact Finset.union_subset (σOp_ext0 S _ _) (σOp_ext0 S _ _)
    have hOO' : O = O' := by
      apply LinearMap.ext_on (span_splitOp S)
      rintro M ⟨A, B, rfl⟩
      rw [hOS, hO', LinearMap.sum_apply]
      have : ∀ Q : ((↥S → F) × (↥S → F)) × ((↥S → F) × (↥S → F)),
          (c Q • pauliSup (ext0 S Q.1.1) (ext0 S Q.1.2) (ext0 S Q.2.1) (ext0 S Q.2.2))
            (splitOp S A B) = splitLB S B (c Q • pauliSup Q.1.1 Q.1.2 Q.2.1 Q.2.2 A) := by
        intro Q
        rw [LinearMap.smul_apply, map_smul]
        congr 1
        have := pauliSup_split S ((ext0 S Q.1.1, ext0 S Q.1.2), (ext0 S Q.2.1, ext0 S Q.2.2))
          (hσ Q) A B
        simp only [res_ext0] at this
        exact this
      simp only [this]
      rw [← map_sum]
      show splitOp S (OS A) B = splitOp S _ B
      congr 1
      conv_lhs => rw [← (bSup : Module.Basis _ ℂ (SupOp F ↥S ↥S)).sum_repr OS]
      rw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl (fun Q _ => ?_)
      simp only [LinearMap.smul_apply, bSup_apply, hc]
    rw [hOO', hO']
    apply Submodule.sum_mem
    intro Q _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨((ext0 S Q.1.1, ext0 S Q.1.2), (ext0 S Q.2.1, ext0 S Q.2.2)), hσ Q, ?_⟩
    rw [bSup_apply]
  · intro hO
    have hle : Submodule.span ℂ ((bSup : Module.Basis _ ℂ (SupOp F X X)) '' {P | σSup P ⊆ S}) ≤
        supInSub S := by
      rw [Submodule.span_le]
      rintro O ⟨P, hP, rfl⟩
      refine ⟨pauliSup (res S P.1.1) (res S P.1.2) (res S P.2.1) (res S P.2.2), fun A B => ?_⟩
      rw [bSup_apply]
      exact pauliSup_split S P hP A B
    exact hle hO

end Support

section Algebra

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma supSupp_pauliSup {X : Type} [Fintype X] [DecidableEq X]
    (P : ((X → F) × (X → F)) × ((X → F) × (X → F))) :
    supSupp (pauliSup P.1.1 P.1.2 P.2.1 P.2.2) = σSup P := by
  classical
  have h := supp_formula (bSup : Module.Basis _ ℂ (SupOp F X X)) σSup (fun v S => SupSuppIn v S)
    (fun v S => supSuppIn_iff S v) (pauliSup P.1.1 P.1.2 P.2.1 P.2.2) (Pi.single P 1) (by
      rw [Finset.sum_eq_single P]
      · simp [bSup_apply]
      · intro Q _ hQ
        simp [Pi.single_apply, hQ]
      · intro h
        exact absurd (Finset.mem_univ _) h)
  unfold supSupp
  rw [h]
  ext x
  simp [Finset.mem_biUnion, Pi.single_apply]

end Algebra


section Transport
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι)

/-- relabel the qudit-index `ι' → A` to `ι → A`. -/
def τA (A : Type) : (ι' → A) ≃ (ι → A) := e.arrowCongr (Equiv.refl A)

@[simp] lemma τA_apply (A : Type) (w : ι' → A) (i : ι) : τA e A w i = w (e.symm i) := rfl

@[simp] lemma τA_symm_apply (A : Type) (w : ι → A) (j : ι') : (τA e A).symm w j = w (e j) := by
  simp [τA, Equiv.arrowCongr]

noncomputable def ψV (A : Type) : ((ι → A) → F) ≃ₗ[F] ((ι' → A) → F) :=
  LinearEquiv.funCongrLeft F F (τA e A)

lemma ψV_apply (A : Type) (f : (ι → A) → F) (w : ι' → A) : ψV (F := F) e A f w = f (τA e A w) := rfl

lemma ψV_symm_apply (A : Type) (f : (ι' → A) → F) (w : ι → A) :
    (ψV (F := F) e A).symm f w = f ((τA e A).symm w) := by
  show (LinearEquiv.funCongrLeft F F (τA e A)).symm f w = _
  rw [LinearEquiv.funCongrLeft_symm]
  rfl

variable {A : Type} [Fintype A] [DecidableEq A]

lemma dot_ψV (f g : (ι → A) → F) : ψV (F := F) e A f ⬝ᵥ ψV e A g = f ⬝ᵥ g := by
  simp only [dotProduct, ψV_apply]
  exact Equiv.sum_comp (τA e A) (fun w => f w * g w)

lemma dual_map_ψV (C : Submodule F ((ι → A) → F)) :
    dual (C.map (ψV (F := F) e A).toLinearMap) = (dual C).map (ψV (F := F) e A).toLinearMap := by
  ext x
  constructor
  · intro hx
    refine ⟨(ψV e A).symm x, ?_, by simp⟩
    intro c hc
    have := hx (ψV e A c) ⟨c, hc, rfl⟩
    rw [← dot_ψV e, LinearEquiv.apply_symm_apply]
    exact this
  · rintro ⟨y, hy, rfl⟩ c ⟨c', hc', rfl⟩
    show ψV e A y ⬝ᵥ ψV e A c' = 0
    rw [dot_ψV]
    exact hy c' hc'

lemma hamming_ψV (f : (ι → A) → F) : hammingNorm (ψV (F := F) e A f) = hammingNorm f := by
  unfold hammingNorm
  apply Finset.card_bij (fun w _ => τA e A w)
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw
  · intro w₁ _ w₂ _ h
    exact (τA e A).injective h
  · intro w hw
    refine ⟨(τA e A).symm w, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rw [ψV_apply, Equiv.apply_symm_apply]
    exact hw

lemma tensorCode_map_ψV (C : ι → Submodule F (A → F)) :
    (tensorCode C).map (ψV (F := F) e A).toLinearMap = tensorCode (fun j => C (e j)) := by
  unfold tensorCode
  rw [Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨g, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨fun j => c (e j), fun j => hc (e j), ?_⟩
    funext v
    rw [LinearEquiv.coe_coe, ψV_apply]
    simp only [τA_apply]
    exact Fintype.prod_equiv e.symm (fun i => c i (v (e.symm i))) (fun j => c (e j) (v j))
      (fun i => by show c i (v (e.symm i)) = c (e (e.symm i)) (v (e.symm i)); rw [Equiv.apply_symm_apply])
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun v => ∏ i, c (e.symm i) (v i), ⟨fun i => c (e.symm i), fun i => by
      simpa using hc (e.symm i), rfl⟩, ?_⟩
    funext v
    rw [LinearEquiv.coe_coe, ψV_apply]
    simp only [τA_apply]
    exact Fintype.prod_equiv e.symm _ _ (fun i => rfl)

end Transport


section TransCode
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι)
variable {m k : ℕ} {K' : Type} [Fintype K'] [DecidableEq K']

noncomputable def ψL : (((ι' → Fin k) ⊕ K') → F) ≃ₗ[F] (((ι → Fin k) ⊕ K') → F) :=
  LinearEquiv.funCongrLeft F F (Equiv.sumCongr (τA e (Fin k)) (Equiv.refl K')).symm

lemma ψL_elim_left (x : (ι' → Fin k) → F) :
    ψL (F := F) (K' := K') e (Sum.elim x (0 : K' → F)) =
      Sum.elim ((ψV e (Fin k)).symm x) (0 : K' → F) := by
  funext z
  rcases z with w | c
  · show Sum.elim x (0 : K' → F) ((Equiv.sumCongr (τA e (Fin k)) (Equiv.refl K')).symm (Sum.inl w)) = _
    simp [ψV_symm_apply]
  · show Sum.elim x (0 : K' → F) ((Equiv.sumCongr (τA e (Fin k)) (Equiv.refl K')).symm (Sum.inr c)) = _
    simp

lemma ψL_elim_right (y : K' → F) :
    ψL (F := F) (k := k) e (Sum.elim (0 : (ι' → Fin k) → F) y) =
      Sum.elim (0 : (ι → Fin k) → F) y := by
  funext z
  rcases z with w | c
  · show Sum.elim (0 : (ι' → Fin k) → F) y
      ((Equiv.sumCongr (τA e (Fin k)) (Equiv.refl K')).symm (Sum.inl w)) = _
    simp
  · show Sum.elim (0 : (ι' → Fin k) → F) y
      ((Equiv.sumCongr (τA e (Fin k)) (Equiv.refl K')).symm (Sum.inr c)) = _
    simp

noncomputable def transCode (D : EncodedCode F (ι → Fin m) (ι → Fin k) K') :
    EncodedCode F (ι' → Fin m) (ι' → Fin k) K' where
  CX := D.CX.map (ψV e (Fin m)).toLinearMap
  CZ := D.CZ.map (ψV e (Fin m)).toLinearMap
  enc := (ψV e (Fin m)).toLinearMap ∘ₗ D.enc ∘ₗ (ψL e).toLinearMap

variable (D : EncodedCode F (ι → Fin m) (ι → Fin k) K')

lemma transCode_stab : (transCode e D).stab = D.stab.map (ψV e (Fin m)).toLinearMap := by
  show (D.CZ.map _) ⊓ dual (D.CX.map _) = (D.CZ ⊓ dual D.CX).map _
  rw [dual_map_ψV, Submodule.map_inf _ (ψV e (Fin m)).injective]

noncomputable def QE : (((ι → Fin m) → F) ⧸ (D.stab : Submodule F ((ι → Fin m) → F))) ≃ₗ[F]
    (((ι' → Fin m) → F) ⧸ ((transCode e D).stab : Submodule F ((ι' → Fin m) → F))) :=
  Submodule.Quotient.equiv D.stab (transCode e D).stab (ψV e (Fin m)) (transCode_stab e D).symm

lemma QE_mk (w : (ι → Fin m) → F) :
    QE e D (D.stab.mkQ w) = (transCode e D).stab.mkQ (ψV e (Fin m) w) := rfl

lemma encQ_trans : (transCode e D).encQ =
    ((QE e D).toLinearMap ∘ₗ D.encQ) ∘ₗ (ψL e).toLinearMap := by
  apply LinearMap.ext; intro z; rfl

lemma map_mkQ_trans (A : Submodule F ((ι → Fin m) → F)) :
    (A.map (ψV e (Fin m)).toLinearMap).map (transCode e D).stab.mkQ =
      (A.map D.stab.mkQ).map (QE e D).toLinearMap := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1

lemma isCSS_trans (hD : D.IsCSSEncoding) : (transCode e D).IsCSSEncoding := by
  obtain ⟨h1, h2, h3, h4⟩ := hD
  have hsup : (transCode e D).CZ ⊔ dual (transCode e D).CX =
      (D.CZ ⊔ dual D.CX).map (ψV e (Fin m)).toLinearMap := by
    show D.CZ.map _ ⊔ dual (D.CX.map _) = _
    rw [dual_map_ψV, Submodule.map_sup]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [encQ_trans]
    exact ((QE e D).injective.comp h1).comp (ψL e).injective
  · rw [hsup, map_mkQ_trans, ← h2, encQ_trans, LinearMap.range_comp, LinearEquiv.range,
      Submodule.map_top, LinearMap.range_comp]
  · show Set.range (fun x => (transCode e D).encQ (Sum.elim x 0)) =
      ((D.CZ.map (ψV e (Fin m)).toLinearMap).map (transCode e D).stab.mkQ : Set _)
    rw [map_mkQ_trans, Submodule.map_coe, ← h3]
    ext q
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨D.encQ (Sum.elim ((ψV e (Fin k)).symm x) 0), ⟨_, rfl⟩, ?_⟩
      rw [encQ_trans]
      simp [ψL_elim_left]
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      refine ⟨ψV e (Fin k) y, ?_⟩
      rw [encQ_trans]
      simp [ψL_elim_left]
  · show Set.range (fun y => (transCode e D).encQ (Sum.elim 0 y)) =
      (((dual (D.CX.map (ψV e (Fin m)).toLinearMap))).map (transCode e D).stab.mkQ : Set _)
    rw [dual_map_ψV, map_mkQ_trans, Submodule.map_coe, ← h4]
    ext q
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨D.encQ (Sum.elim 0 y), ⟨_, rfl⟩, ?_⟩
      rw [encQ_trans]
      simp [ψL_elim_right]
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      refine ⟨y, ?_⟩
      rw [encQ_trans]
      simp [ψL_elim_right]

end TransCode


section InFamT
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {u n k : ℕ} {K' : Type} [Fintype K'] [DecidableEq K']

def eU (u : ℕ) : ↥(Finset.univ : Finset (Fin u)) ≃ Fin u :=
  Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x)

lemma eU_apply (j : ↥(Finset.univ : Finset (Fin u))) : eU u j = j.1 := rfl

lemma inFam_trans (𝒞 : Fin u → Set (EncodedCode F (Fin n) (Fin k) Empty))
    (D : EncodedCode F (Fin u → Fin n) (Fin u → Fin k) K') (hD : InFam 𝒞 id D) :
    InFam 𝒞 Subtype.val (transCode (eU u) D) := by
  obtain ⟨Ci, hCi, h1, h2, h3, h4⟩ := hD
  have hX : D.CX = tensorCode (fun i => (Ci i).CX) := congr_arg CSSCode.CX h2
  have hZ : D.CZ = tensorCode (fun i => (Ci i).CZ) := congr_arg CSSCode.CZ h2
  refine ⟨fun j => Ci j.1, fun j => hCi j.1, fun j => h1 j.1, ?_, isCSS_trans _ D h3, ?_⟩
  · show (⟨D.CX.map (ψV (eU u) (Fin n)).toLinearMap, D.CZ.map (ψV (eU u) (Fin n)).toLinearMap⟩ :
      CSSCode F _) = ⟨tensorCode _, tensorCode _⟩
    rw [hX, hZ, tensorCode_map_ψV, tensorCode_map_ψV]
    rfl
  · intro x
    set x0 : ∀ i : Fin u, Fin k → F := fun i => x ((eU u).symm i)
    have htv : (ψV (eU u) (Fin k)).symm (tensorVec x) = tensorVec x0 := by
      funext w
      rw [ψV_symm_apply]
      simp only [tensorVec, τA_symm_apply, x0]
      exact Fintype.prod_equiv (eU u) (fun j => x j (w (eU u j)))
        (fun i => x ((eU u).symm i) (w i)) (fun j => by
          show x j (w (eU u j)) = x ((eU u).symm (eU u j)) (w (eU u j))
          rw [Equiv.symm_apply_apply])
    have h := h4 x0
    have hm : ψV (eU u) (Fin n) (D.enc (Sum.elim (tensorVec x0) 0) -
        tensorVec (fun i => (Ci i).enc (Sum.elim (x0 i) 0))) ∈ (transCode (eU u) D).stab := by
      rw [transCode_stab]
      exact ⟨_, h, rfl⟩
    have e1 : (transCode (eU u) D).enc (Sum.elim (tensorVec x) 0) =
        ψV (eU u) (Fin n) (D.enc (Sum.elim (tensorVec x0) 0)) := by
      show ψV (eU u) (Fin n) (D.enc (ψL (eU u) (Sum.elim (tensorVec x) (0 : K' → F)))) = _
      rw [ψL_elim_left, htv]
    have e2 : tensorVec (fun j : ↥(Finset.univ : Finset (Fin u)) => (Ci j.1).enc (Sum.elim (x j) 0)) =
        ψV (eU u) (Fin n) (tensorVec (fun i => (Ci i).enc (Sum.elim (x0 i) 0))) := by
      funext w
      rw [ψV_apply]
      simp only [tensorVec, τA_apply, x0]
      exact Fintype.prod_equiv (eU u) (fun j => (Ci j.1).enc (Sum.elim (x j) 0) (w j))
        (fun i => (Ci i).enc (Sum.elim (x ((eU u).symm i)) 0) (w ((eU u).symm i)))
        (fun j => by simp only [Equiv.symm_apply_apply]; rfl)
    rw [e1, e2, ← map_sub]
    exact hm

lemma distZ_le {V K K₂ : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    [Fintype K₂] [DecidableEq K₂] (D : EncodedCode F V K K₂) (w : V → F)
    (hw1 : w ∈ D.CZ) (hw2 : w ∉ dual D.CX) : D.dist ≤ (hammingNorm w : ℕ∞) := by
  refine le_trans (min_le_right _ _) ?_
  unfold CSSCode.distZ
  exact iInf₂_le w ⟨Submodule.mem_sup_left hw1, hw2⟩

lemma weight_bound (hu : 1 ≤ u) (𝒞 : Fin u → Set (EncodedCode F (Fin n) (Fin k) Empty))
    (hsuit : IsSuitableFT 𝒞 (dPar n))
    (D : EncodedCode F (Fin u → Fin n) (Fin u → Fin k) K') (hD : InFam 𝒞 id D)
    (w : (Fin u → Fin n) → F) (hw1 : w ∈ D.CZ) (hw2 : w ∉ dual D.CX) :
    dPar n u ≤ (hammingNorm w : ℝ) := by
  have hI : (Finset.univ : Finset (Fin u)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have h := hsuit.productDist Finset.univ hI K' (transCode (eU u) D) (inFam_trans 𝒞 D hD)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have hw1' : ψV (eU u) (Fin n) w ∈ (transCode (eU u) D).CZ := ⟨w, hw1, rfl⟩
  have hw2' : ψV (eU u) (Fin n) w ∉ dual (transCode (eU u) D).CX := by
    intro hc
    show False
    have : ψV (eU u) (Fin n) w ∈ (dual D.CX).map (ψV (eU u) (Fin n)).toLinearMap := by
      rw [← dual_map_ψV]; exact hc
    obtain ⟨w', hw', he⟩ := this
    have : w' = w := (ψV (eU u) (Fin n)).injective he
    subst this
    exact hw2 hw'
  have h2 := distZ_le _ _ hw1' hw2'
  rw [hamming_ψV] at h2
  have h3 : ENNReal.ofReal (dPar n u) ≤ ((hammingNorm w : ℕ∞) : ENNReal) :=
    le_trans h (by exact_mod_cast h2)
  have h4 : ((hammingNorm w : ℕ∞) : ENNReal) = (hammingNorm w : ENNReal) := by simp
  rw [h4] at h3
  have h5 := (ENNReal.ofReal_le_iff_le_toReal (by simp)).1 h3
  simpa using h5

end InFamT


section CodeFacts
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {V K K₂ : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  [Fintype K₂] [DecidableEq K₂]

lemma stab_le_CZ (D : EncodedCode F V K K₂) : D.stab ≤ D.CZ := inf_le_left
lemma stab_le_dual (D : EncodedCode F V K K₂) : D.stab ≤ dual D.CX := inf_le_right

lemma dual_anti {A B : Submodule F (V → F)} (h : A ≤ B) : dual B ≤ dual A :=
  fun x hx c hc => hx c (h hc)

lemma enc_left_mem_CZ (D : EncodedCode F V K K₂) (hD : D.IsCSSEncoding) (x : K → F) :
    D.enc (Sum.elim x 0) ∈ D.CZ := by
  have h3 := hD.2.2.1
  have hm : D.encQ (Sum.elim x 0) ∈ (D.CZ.map D.stab.mkQ : Set _) := by
    rw [← h3]; exact ⟨x, rfl⟩
  obtain ⟨c, hc, hce⟩ := hm
  have hs : c - D.enc (Sum.elim x 0) ∈ D.stab := (Submodule.Quotient.eq _).1 hce
  have h2 : D.enc (Sum.elim x 0) = c - (c - D.enc (Sum.elim x 0)) := by abel
  rw [h2]
  exact D.CZ.sub_mem hc (stab_le_CZ D hs)

lemma enc_inj' (D : EncodedCode F V K K₂) (hD : D.IsCSSEncoding) (z : K ⊕ K₂ → F)
    (h : D.enc z ∈ D.stab) : z = 0 := by
  apply hD.1
  show D.stab.mkQ (D.enc z) = D.stab.mkQ (D.enc 0)
  rw [map_zero, map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).2 h

variable (D : EncodedCode F V K K₂) (S : Finset K)

lemma extendZero_eq (x : ↥S ⊕ Empty → F) :
    extendZero S x = Sum.elim (fun κ => if h : κ ∈ S then x (Sum.inl ⟨κ, h⟩) else 0)
      (0 : K₂ → F) := by
  funext z
  rcases z with κ | c
  · by_cases h : κ ∈ S <;> simp [extendZero, h]
  · simp [extendZero]

lemma restrict_enc_mem_CZ (hD : D.IsCSSEncoding) (x : ↥S ⊕ Empty → F) :
    (restrictCode D S).enc x ∈ D.CZ := by
  show D.enc (extendZero S x) ∈ D.CZ
  rw [extendZero_eq]
  exact enc_left_mem_CZ D hD _

lemma restrict_CZ_le (hD : D.IsCSSEncoding) : (restrictCode D S).CZ ≤ D.CZ := by
  show LinearMap.range (D.enc ∘ₗ extendZero S) ⊔ D.stab ≤ D.CZ
  refine sup_le ?_ (stab_le_CZ D)
  rintro _ ⟨x, rfl⟩
  exact restrict_enc_mem_CZ D S hD x

lemma restrict_stab_le (hD : D.IsCSSEncoding) : (restrictCode D S).stab ≤ D.stab := by
  intro v hv
  exact ⟨restrict_CZ_le D S hD hv.1, dual_anti (le_sup_left : D.CX ≤ D.CX ⊔ dual D.CZ) hv.2⟩

lemma extendZero_inj (x : ↥S ⊕ Empty → F) (h : extendZero (K' := K₂) S x = 0) : x = 0 := by
  funext z
  rcases z with ⟨κ, hκ⟩ | c
  · have := congr_fun h (Sum.inl κ)
    rw [extendZero_eq] at this
    simpa [hκ] using this
  · exact c.elim

lemma restrict_enc_inj0 (hD : D.IsCSSEncoding) (x : ↥S ⊕ Empty → F)
    (h : (restrictCode D S).enc x ∈ D.stab) : x = 0 :=
  extendZero_inj (K₂ := K₂) S x (enc_inj' D hD _ h)

lemma restrict_enc_inj (hD : D.IsCSSEncoding) (x : ↥S ⊕ Empty → F)
    (h : (restrictCode D S).enc x ∈ (restrictCode D S).stab) : x = 0 :=
  restrict_enc_inj0 D S hD x (restrict_stab_le D S hD h)

/-- Nontrivial restricted logicals avoid `C_X^⊥`. -/
lemma restrict_logical (hD : D.IsCSSEncoding) (x : ↥S → F) (hx : x ≠ 0)
    (s : V → F) (hs : s ∈ (restrictCode D S).stab) :
    (restrictCode D S).enc (Sum.elim x 0) + s ∈ D.CZ ∧
      (restrictCode D S).enc (Sum.elim x 0) + s ∉ dual D.CX := by
  have hs' := restrict_stab_le D S hD hs
  refine ⟨D.CZ.add_mem (restrict_enc_mem_CZ D S hD _) (stab_le_CZ D hs'), ?_⟩
  intro hw
  have hmem : (restrictCode D S).enc (Sum.elim x 0) + s ∈ D.stab :=
    ⟨D.CZ.add_mem (restrict_enc_mem_CZ D S hD _) (stab_le_CZ D hs'), hw⟩
  have h2 : (restrictCode D S).enc (Sum.elim x 0) ∈ D.stab := by
    have := D.stab.sub_mem hmem hs'
    simpa using this
  have := restrict_enc_inj0 D S hD _ h2
  apply hx
  funext κ
  exact congr_fun this (Sum.inl κ)

end CodeFacts

section Decode
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {V K K₂ : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  [Fintype K₂] [DecidableEq K₂]
variable (D : EncodedCode F V K K₂) (S : Finset K)

lemma cosetDist_le (y : V → F) (x : ↥S → F) (s : V → F) (hs : s ∈ (restrictCode D S).stab) :
    cosetDist (restrictCode D S) y x ≤
      hammingDist y ((restrictCode D S).enc (Sum.elim x 0) + s) := by
  unfold cosetDist
  exact ciInf_le (OrderBot.bddBelow _) (⟨s, hs⟩ : (restrictCode D S).stab)

lemma xmin_small (hD : D.IsCSSEncoding) (xmin : (V → F) → (↥S → F))
    (hxmin : IsXmin (restrictCode D S) xmin) (dZ : ℝ)
    (hdist : ∀ w, w ∈ D.CZ → w ∉ dual D.CX → dZ ≤ hammingNorm w)
    (e : V → F) (he : 2 * (hammingNorm e : ℝ) < dZ) : xmin e = 0 := by
  by_contra hx
  have h1 := hxmin.1 e 0
  have h2 : cosetDist (restrictCode D S) e 0 ≤ hammingNorm e := by
    have := cosetDist_le D S e 0 0 (Submodule.zero_mem _)
    have hz : (restrictCode D S).enc (Sum.elim (0 : ↥S → F) 0) + 0 = 0 := by
      have : (Sum.elim (0 : ↥S → F) (0 : Empty → F)) = 0 := by
        funext z; rcases z with z | z <;> rfl
      rw [this, map_zero, add_zero]
    rw [hz, hammingDist_zero_right] at this
    exact this
  have h3 : (hammingNorm e : ℝ) < cosetDist (restrictCode D S) e (xmin e) := by
    unfold cosetDist
    have hne : Nonempty (restrictCode D S).stab := ⟨⟨0, Submodule.zero_mem _⟩⟩
    have : hammingNorm e + 1 ≤ ⨅ s : (restrictCode D S).stab,
        hammingDist e ((restrictCode D S).enc (Sum.elim (xmin e) 0) + s) := by
      apply le_ciInf
      rintro ⟨s, hs⟩
      obtain ⟨hw1, hw2⟩ := restrict_logical D S hD (xmin e) hx s hs
      have hw := hdist _ hw1 hw2
      have htri : hammingNorm ((restrictCode D S).enc (Sum.elim (xmin e) 0) + s) ≤
          hammingDist e ((restrictCode D S).enc (Sum.elim (xmin e) 0) + s) + hammingNorm e := by
        rw [← hammingDist_zero_right, ← hammingDist_zero_right e]
        calc hammingDist ((restrictCode D S).enc (Sum.elim (xmin e) 0) + s) 0
            ≤ hammingDist ((restrictCode D S).enc (Sum.elim (xmin e) 0) + s) e +
                hammingDist e 0 := hammingDist_triangle _ _ _
          _ = _ := by rw [hammingDist_comm]
      have : (hammingNorm e : ℝ) + 1 ≤
          (hammingDist e ((restrictCode D S).enc (Sum.elim (xmin e) 0) + s) : ℝ) := by
        have h' : (hammingNorm ((restrictCode D S).enc (Sum.elim (xmin e) 0) + s) : ℝ) ≤
            (hammingDist e ((restrictCode D S).enc (Sum.elim (xmin e) 0) + s) : ℝ) +
              hammingNorm e := by exact_mod_cast htri
        have hlt : (hammingNorm e : ℝ) <
            (hammingDist e ((restrictCode D S).enc (Sum.elim (xmin e) 0) + s) : ℝ) := by
          linarith
        have := (Nat.cast_lt (α := ℝ)).1 hlt
        exact_mod_cast this
      exact_mod_cast this
    have : (hammingNorm e : ℝ) + 1 ≤ (⨅ s : (restrictCode D S).stab,
        hammingDist e ((restrictCode D S).enc (Sum.elim (xmin e) 0) + s) : ℕ) := by
      exact_mod_cast this
    linarith
  have h4 : (cosetDist (restrictCode D S) e (xmin e) : ℝ) ≤ hammingNorm e := by
    exact_mod_cast le_trans h1 h2
  linarith

end Decode






section Helpers
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
theorem apply_eq_liouville {X Y : Type} [Fintype X] [DecidableEq X] (O : SupOp F X Y) (σ : Op F X)
    (y y' : Y → F) : O σ y y' = ∑ a, ∑ a', liouville O (y, y') (a, a') * σ a a' := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single σ]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  have : Matrix.single a a' (σ a a') = σ a a' • Matrix.single a a' (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- the block of `ρ` at fixed external labels -/
def blk {X L : Type} (ρ : Op F (X ⊕ L)) (r r' : L → F) : Op F X :=
  Matrix.of fun a a' => ρ (Sum.elim a r) (Sum.elim a' r')

theorem tensorId_apply {X Y L : Type} [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
    (O : SupOp F X Y) (ρ : Op F (X ⊕ L)) (y y' : (Y ⊕ L) → F) :
    tensorId O L ρ y y' = O (blk ρ (y ∘ Sum.inr) (y' ∘ Sum.inr)) (y ∘ Sum.inl) (y' ∘ Sum.inl) := by
  rw [apply_eq_liouville O]
  show (∑ x : (X ⊕ L) → F, ∑ x' : (X ⊕ L) → F,
    (liouville O (y ∘ Sum.inl, y' ∘ Sum.inl) (x ∘ Sum.inl, x' ∘ Sum.inl) *
      liouville (LinearMap.id : SupOp F L L) (y ∘ Sum.inr, y' ∘ Sum.inr)
        (x ∘ Sum.inr, x' ∘ Sum.inr)) * ρ x x') = _
  let e := (Equiv.sumArrowEquivProdArrow X L F).symm
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (y ∘ Sum.inr)]
  · rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single (y' ∘ Sum.inr)]
    · simp [e, liouville, blk, Equiv.sumArrowEquivProdArrow, Matrix.single_apply]
    · intro r' _ hr'
      simp [e, liouville, Equiv.sumArrowEquivProdArrow, Matrix.single_apply, hr']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ hr
    refine Finset.sum_eq_zero fun x' _ => ?_
    simp [e, liouville, Equiv.sumArrowEquivProdArrow, Matrix.single_apply, hr]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem tensorId_comp {X Y Z L : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype L] [DecidableEq L] (A : SupOp F Y Z) (B : SupOp F X Y) :
    tensorId (A ∘ₗ B) L = tensorId A L ∘ₗ tensorId B L := by
  refine LinearMap.ext fun ρ => ?_
  refine Matrix.ext fun y y' => ?_
  rw [LinearMap.comp_apply, tensorId_apply, tensorId_apply, LinearMap.comp_apply]
  have : blk ((tensorId B L) ρ) (y ∘ Sum.inr) (y' ∘ Sum.inr)
      = B (blk ρ (y ∘ Sum.inr) (y' ∘ Sum.inr)) := by
    refine Matrix.ext fun a a' => ?_
    simp only [blk, Matrix.of_apply]
    rw [tensorId_apply]
    rfl
  rw [this]


variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem cfZMap_apply (g : (A → F) → (B → F)) (ζ : (A → F) → ℂ) (ρ : Op F A) (y y' : B → F) :
    cfZMap g ζ ρ y y' = ∑ x, if y = g x ∧ y' = g x then ζ x * ρ x x else 0 := by
  show (∑ x : A → F, ∑ x' : A → F,
    (if x = x' ∧ y = g x ∧ y' = g x then ζ x else 0) * ρ x x') = _
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · by_cases h : y = g x ∧ y' = g x
    · simp [h]
    · simp [h]
  · intro x' _ hx'
    simp [Ne.symm hx']
  · intro h; exact absurd (Finset.mem_univ _) h

end Helpers

section Enc
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {V K K' L : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  [Fintype K'] [DecidableEq K'] [IsEmpty K'] [Fintype L] [DecidableEq L]

lemma sum_three (f : (((K ⊕ K') ⊕ L) → F) → ℂ) :
    ∑ X, f X = ∑ x : K → F, ∑ l : L → F, f (Sum.elim (Sum.elim x 0) l) := by
  let e : (((K ⊕ K') ⊕ L) → F) ≃ ((K → F) × (K' → F)) × (L → F) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow _ _ _) (Equiv.refl _))
  rw [Fintype.sum_equiv e f (fun q => f (Sum.elim (Sum.elim q.1.1 q.1.2) q.2)) (fun X => by
    congr 1
    funext z
    rcases z with (z | z) | z <;> rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Fintype.sum_unique]
  have h0 : (default : K' → F) = 0 := Subsingleton.elim _ _
  rw [h0]

lemma encodeExt_apply (D : DecoratedCode F V K K') (ρ : Op F (K ⊕ L)) (w w' : V → F)
    (r r' : L → F) :
    D.encodeExt L ρ 1 (Sum.elim w r) (Sum.elim w' r') =
      ∑ x : K → F, ∑ x' : K → F, D.isometry w (Sum.elim x 0) *
        ρ (Sum.elim x r) (Sum.elim x' r') * star (D.isometry w' (Sum.elim x' 0)) := by
  set W : Matrix ((V ⊕ L) → F) (((K ⊕ K') ⊕ L) → F) ℂ := Matrix.of fun y x =>
    D.isometry (y ∘ Sum.inl) (x ∘ Sum.inl) * (if y ∘ Sum.inr = x ∘ Sum.inr then 1 else 0) with hW
  set G : Op F ((K ⊕ K') ⊕ L) := Matrix.of fun x x' =>
    ρ (Sum.elim (fun k => x (Sum.inl (Sum.inl k))) (fun l => x (Sum.inr l)))
      (Sum.elim (fun k => x' (Sum.inl (Sum.inl k))) (fun l => x' (Sum.inr l))) *
    (1 : Op F K') (fun k => x (Sum.inl (Sum.inr k))) (fun k => x' (Sum.inl (Sum.inr k))) with hG
  have hdef : D.encodeExt L ρ 1 = W * G * Wᴴ := rfl
  rw [hdef, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [sum_three]
  have hWE : ∀ (Y : (V ⊕ L) → F) (x : K → F) (l : L → F),
      W Y (Sum.elim (Sum.elim x 0) l) =
        D.isometry (Y ∘ Sum.inl) (Sum.elim x 0) * (if Y ∘ Sum.inr = l then 1 else 0) :=
    fun _ _ _ => rfl
  have h1 : ∀ g g' : K' → F, (1 : Op F K') g g' = 1 := fun g g' => by
    rw [Subsingleton.elim g g', Matrix.one_apply_eq]
  have hGE : ∀ (x x' : K → F) (l l' : L → F),
      G (Sum.elim (Sum.elim x 0) l) (Sum.elim (Sum.elim x' 0) l') =
        ρ (Sum.elim x l) (Sum.elim x' l') := by
    intro x x' l l'
    rw [hG, Matrix.of_apply, h1, mul_one]
    rfl
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  rw [Finset.sum_eq_single r']
  · rw [sum_three]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_eq_single r]
    · rw [hWE, hWE, hGE]
      have e1 : (Sum.elim w r : (V ⊕ L) → F) ∘ Sum.inr = r := rfl
      have e2 : (Sum.elim w' r' : (V ⊕ L) → F) ∘ Sum.inr = r' := rfl
      have e3 : (Sum.elim w r : (V ⊕ L) → F) ∘ Sum.inl = w := rfl
      have e4 : (Sum.elim w' r' : (V ⊕ L) → F) ∘ Sum.inl = w' := rfl
      rw [e1, e2, e3, e4, if_pos rfl, if_pos rfl, mul_one, mul_one]
    · intro l _ hl
      rw [hWE]
      have e1 : (Sum.elim w r : (V ⊕ L) → F) ∘ Sum.inr = r := rfl
      rw [e1, if_neg (fun h => hl h.symm)]
      simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro l' _ hl'
    apply Finset.sum_eq_zero
    intro X _
    rw [hWE]
    have e2 : (Sum.elim w' r' : (V ⊕ L) → F) ∘ Sum.inr = r' := rfl
    rw [e2, if_neg (fun h => hl' h.symm)]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

end Enc


section Union
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {u n k : ℕ} {K₀' : Type} [Fintype K₀'] [DecidableEq K₀']
variable (C₀ : EncodedCode F (Fin u → Fin n) (Fin u → Fin k) K₀') (K : Finset (Fin u → Fin k))
  (b : ℕ)

lemma union_enc (x : (Σ _ : Fin b, ↥K) → F) (i : Fin b) (v : Fin u → Fin n) :
    (simCodePow C₀ K b 0).enc (Sum.elim x 0) ⟨i, v⟩ =
      (restrictCode C₀ K).enc (Sum.elim (fun κ => x ⟨i, κ⟩) 0) v := by
  show (restrictCode C₀ K).enc ((Sum.elim x (0 : (Σ _ : Fin b, Empty) → F)) ∘
    Sum.map (fun κ => (⟨i, κ⟩ : Σ _ : Fin b, ↥K)) (fun e => (⟨i, e⟩ : Σ _ : Fin b, Empty))) v = _
  have h : ((Sum.elim x (0 : (Σ _ : Fin b, Empty) → F)) ∘
      Sum.map (fun κ => (⟨i, κ⟩ : Σ _ : Fin b, ↥K)) (fun e => (⟨i, e⟩ : Σ _ : Fin b, Empty))) =
      Sum.elim (fun κ => x ⟨i, κ⟩) (0 : Empty → F) := by
    funext z
    rcases z with z | z
    · rfl
    · exact z.elim
  rw [h]

lemma union_mem_CZ (w : (Σ _ : Fin b, Fin u → Fin n) → F) :
    w ∈ (simCodePow C₀ K b 0).CZ ↔ ∀ i, (fun v => w ⟨i, v⟩) ∈ (restrictCode C₀ K).CZ := by
  show w ∈ (Submodule.pi Set.univ fun _ => (restrictCode C₀ K).CZ).comap
    (LinearMap.pi fun i => LinearMap.funLeft F F (Sigma.mk i)) ↔ _
  rw [Submodule.mem_comap, Submodule.mem_pi]
  simp only [Set.mem_univ, true_implies, LinearMap.pi_apply, LinearMap.funLeft_apply]
  rfl

lemma union_mem_CX (w : (Σ _ : Fin b, Fin u → Fin n) → F) :
    w ∈ (simCodePow C₀ K b 0).CX ↔ ∀ i, (fun v => w ⟨i, v⟩) ∈ (restrictCode C₀ K).CX := by
  show w ∈ (Submodule.pi Set.univ fun _ => (restrictCode C₀ K).CX).comap
    (LinearMap.pi fun i => LinearMap.funLeft F F (Sigma.mk i)) ↔ _
  rw [Submodule.mem_comap, Submodule.mem_pi]
  simp only [Set.mem_univ, true_implies, LinearMap.pi_apply, LinearMap.funLeft_apply]
  rfl

lemma union_mem_dualCX (w : (Σ _ : Fin b, Fin u → Fin n) → F) :
    w ∈ dual (simCodePow C₀ K b 0).CX ↔
      ∀ i, (fun v => w ⟨i, v⟩) ∈ dual (restrictCode C₀ K).CX := by
  constructor
  · intro hw i c hc
    let c' : (Σ _ : Fin b, Fin u → Fin n) → F := fun p => if p.1 = i then c p.2 else 0
    have hc' : c' ∈ (simCodePow C₀ K b 0).CX := by
      rw [union_mem_CX]
      intro j
      by_cases hj : j = i
      · subst hj
        have : (fun v => c' ⟨j, v⟩) = c := by funext v; simp [c']
        rw [this]; exact hc
      · have : (fun v => c' ⟨j, v⟩) = 0 := by funext v; simp [c', hj]
        rw [this]; exact Submodule.zero_mem _
    have := hw c' hc'
    rw [dotProduct, Fintype.sum_sigma] at this
    rw [Finset.sum_eq_single i] at this
    · simpa [c', dotProduct] using this
    · intro j _ hj
      simp [c', hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro hw c hc
    rw [union_mem_CX] at hc
    rw [dotProduct, Fintype.sum_sigma]
    apply Finset.sum_eq_zero
    intro i _
    exact hw i _ (hc i)

lemma union_mem_stab (w : (Σ _ : Fin b, Fin u → Fin n) → F) :
    w ∈ (simCodePow C₀ K b 0).stab ↔ ∀ i, (fun v => w ⟨i, v⟩) ∈ (restrictCode C₀ K).stab := by
  show w ∈ (simCodePow C₀ K b 0).CZ ⊓ dual (simCodePow C₀ K b 0).CX ↔
    ∀ i, (fun v => w ⟨i, v⟩) ∈ (restrictCode C₀ K).CZ ⊓ dual (restrictCode C₀ K).CX
  rw [Submodule.mem_inf, union_mem_CZ, union_mem_dualCX]
  simp only [Submodule.mem_inf]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

end Union


section Main1
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {u n k : ℕ} {K₀' : Type} [Fintype K₀'] [DecidableEq K₀']
variable (C₀ : EncodedCode F (Fin u → Fin n) (Fin u → Fin k) K₀') (K : Finset (Fin u → Fin k))
  (b : ℕ)

lemma union_enc_add (x x' : (Σ _ : Fin b, ↥K) → F) :
    (simCodePow C₀ K b 0).enc (Sum.elim (x + x') 0) =
      (simCodePow C₀ K b 0).enc (Sum.elim x 0) + (simCodePow C₀ K b 0).enc (Sum.elim x' 0) := by
  rw [← map_add]
  congr 1
  funext z
  rcases z with z | z
  · rfl
  · exact z.2.elim

lemma g_trans (xmin : ((Fin u → Fin n) → F) → (↥K → F))
    (hxmin : IsXmin (restrictCode C₀ K) xmin)
    (y y₀ : (Σ _ : Fin b, Fin u → Fin n) → F) (x₀ : (Σ _ : Fin b, ↥K) → F)
    (h : y₀ - (simCodePow C₀ K b 0).enc (Sum.elim x₀ 0) ∈ (simCodePow C₀ K b 0).stab) :
    xminPow b xmin (y + y₀) = xminPow b xmin y + x₀ := by
  funext p
  rcases p with ⟨i, κ⟩
  have hi := (union_mem_stab C₀ K b _).1 h i
  have hi' : (fun v => y₀ ⟨i, v⟩) - (restrictCode C₀ K).enc (Sum.elim (fun κ => x₀ ⟨i, κ⟩) 0) ∈
      (restrictCode C₀ K).stab := by
    have e : (fun v => (y₀ - (simCodePow C₀ K b 0).enc (Sum.elim x₀ 0)) ⟨i, v⟩) =
        (fun v => y₀ ⟨i, v⟩) - (restrictCode C₀ K).enc (Sum.elim (fun κ => x₀ ⟨i, κ⟩) 0) := by
      funext v
      simp only [Pi.sub_apply]
      rw [union_enc]
    rw [← e]; exact hi
  have := hxmin.2 (fun v => y ⟨i, v⟩) (fun κ => x₀ ⟨i, κ⟩) (fun v => y₀ ⟨i, v⟩) hi'
  show xmin (fun v => (y + y₀) ⟨i, v⟩) κ = xmin (fun v => y ⟨i, v⟩) κ + x₀ ⟨i, κ⟩
  have e2 : (fun v => (y + y₀) ⟨i, v⟩) = (fun v => y ⟨i, v⟩) + (fun v => y₀ ⟨i, v⟩) := rfl
  rw [e2, this]
  rfl

lemma g_zero (xmin : ((Fin u → Fin n) → F) → (↥K → F)) (h0 : xmin 0 = 0) :
    xminPow b xmin 0 = 0 := by
  funext p
  show xmin (fun _ => 0) p.2 = 0
  have : (fun _ : Fin u → Fin n => (0 : F)) = 0 := rfl
  rw [this, h0]
  rfl

open Classical in
lemma iso_apply (w : (Σ _ : Fin b, Fin u → Fin n) → F) (x : (Σ _ : Fin b, ↥K) → F) :
    (simCodePow C₀ K b 0).isometry w (Sum.elim x 0) =
      if w - (simCodePow C₀ K b 0).enc (Sum.elim x 0) ∈ (simCodePow C₀ K b 0).stab then
        ((Real.sqrt (Nat.card (simCodePow C₀ K b 0).stab) : ℂ))⁻¹ else 0 := rfl

open Classical in
lemma sum_iso (xmin : ((Fin u → Fin n) → F) → (↥K → F))
    (hxmin : IsXmin (restrictCode C₀ K) xmin) (h0 : xmin 0 = 0)
    (w : (Σ _ : Fin b, Fin u → Fin n) → F) (f : ((Σ _ : Fin b, ↥K) → F) → ℂ) :
    ∑ x, (simCodePow C₀ K b 0).isometry w (Sum.elim x 0) * f x =
      (if w - (simCodePow C₀ K b 0).enc (Sum.elim (xminPow b xmin w) 0) ∈
          (simCodePow C₀ K b 0).stab then
        ((Real.sqrt (Nat.card (simCodePow C₀ K b 0).stab) : ℂ))⁻¹ else 0) *
        f (xminPow b xmin w) := by
  rw [Finset.sum_eq_single (xminPow b xmin w)]
  · rw [iso_apply]
  · intro x _ hx
    rw [iso_apply, if_neg, zero_mul]
    intro hm
    apply hx
    have := g_trans C₀ K b xmin hxmin 0 w x hm
    rw [zero_add, g_zero K b xmin h0, zero_add] at this
    exact this.symm
  · intro h; exact absurd (Finset.mem_univ _) h

open Classical in
lemma sum_iso' (xmin : ((Fin u → Fin n) → F) → (↥K → F))
    (hxmin : IsXmin (restrictCode C₀ K) xmin) (h0 : xmin 0 = 0)
    (w : (Σ _ : Fin b, Fin u → Fin n) → F) (f : ((Σ _ : Fin b, ↥K) → F) → ℂ) :
    ∑ x, f x * star ((simCodePow C₀ K b 0).isometry w (Sum.elim x 0)) =
      f (xminPow b xmin w) *
      (if w - (simCodePow C₀ K b 0).enc (Sum.elim (xminPow b xmin w) 0) ∈
          (simCodePow C₀ K b 0).stab then
        ((Real.sqrt (Nat.card (simCodePow C₀ K b 0).stab) : ℂ))⁻¹ else 0) := by
  rw [Finset.sum_eq_single (xminPow b xmin w)]
  · rw [iso_apply]
    split_ifs
    · rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    · simp
  · intro x _ hx
    rw [iso_apply, if_neg, star_zero, mul_zero]
    intro hm
    apply hx
    have := g_trans C₀ K b xmin hxmin 0 w x hm
    rw [zero_add, g_zero K b xmin h0, zero_add] at this
    exact this.symm
  · intro h; exact absurd (Finset.mem_univ _) h

end Main1

section PauliDiag
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {X : Type} [Fintype X] [DecidableEq X]

lemma pauliSup_diag (a z a' z' : X → F) (M : Op F X) (v : X → F) :
    pauliSup a z a' z' M v v =
      traceChar F (z ⬝ᵥ (v - a)) * M (v - a) (v + a') * traceChar F (z' ⬝ᵥ v) := by
  show (pauli a z * (M * pauli a' z')) v v = _
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (v - a)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (v + a')]
    · rw [pauli_apply, pauli_apply, if_pos (by abel), if_pos rfl]
      ring
    · intro w _ hw
      rw [pauli_apply, if_neg hw, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro w _ hw
    rw [pauli_apply, if_neg, zero_mul]
    intro h; apply hw; rw [h]; abel
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pauliSup_X_diag (a a' : X → F) (M : Op F X) (v : X → F) :
    pauliSup a 0 a' 0 M v v = M (v - a) (v + a') := by
  rw [pauliSup_diag]
  simp [zero_dotProduct, traceChar_zero]

end PauliDiag


section Main2
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {u n k : ℕ} {K₀' : Type} [Fintype K₀'] [DecidableEq K₀']

open Classical in
theorem main710 (C₀ : EncodedCode F (Fin u → Fin n) (Fin u → Fin k) K₀')
    (hD : C₀.IsCSSEncoding)
    (K : Finset (Fin u → Fin k)) (b : ℕ) (Bin : Finset (Fin b))
    (xmin : ((Fin u → Fin n) → F) → (↥K → F)) (hxmin : IsXmin (restrictCode C₀ K) xmin)
    (dZ : ℝ) (hdist : ∀ w, w ∈ C₀.CZ → w ∉ dual C₀.CX → dZ ≤ hammingNorm w) (hdZ : 0 < dZ)
    (ℓ : ℕ) (ρ : Op F ((Σ _ : Fin b, ↥K) ⊕ Fin ℓ))
    (a z a' z' : (Σ _ : Fin b, Fin u → Fin n) → F)
    (hs1 : ∀ i ∈ Bin, 2 * (hammingNorm (fun v => a ⟨i, v⟩) : ℝ) < dZ)
    (hs2 : ∀ i ∈ Bin, 2 * (hammingNorm (fun v => a ⟨i, v⟩ + a' ⟨i, v⟩) : ℝ) < dZ)
    (ξ : ((Σ _ : Fin b, Fin u → Fin n) → F) → ℂ) :
    ∃ (ζb : ((Σ _ : Fin b, ↥K) → F) → ℂ) (Lb : SupOp F (Σ _ : Fin b, ↥K) (Σ _ : Fin b, ↥K)),
      IsPauliSup Lb ∧ supSupp Lb ⊆ Finset.univ.filter (fun p => p.1 ∉ Bin) ∧ ∃ c : ℂ,
        tensorId (cfZMap (xminPow b xmin) ξ) (Fin ℓ)
          (tensorId (pauliSup a z a' z') (Fin ℓ) ((simCodePow C₀ K b 0).encodeExt (Fin ℓ) ρ 1)) =
          c • tensorId (cfZMap id ζb ∘ₗ Lb) (Fin ℓ) ρ := by
  haveI : IsEmpty (Σ _ : Fin b, Empty) := ⟨fun p => p.2.elim⟩
  have h0 : xmin 0 = 0 := xmin_small C₀ K hD xmin hxmin dZ hdist 0 (by simp [hdZ])
  have hg0 : xminPow b xmin 0 = 0 := g_zero K b xmin h0
  let s0 : ℂ := ((Real.sqrt (Nat.card (simCodePow C₀ K b 0).stab) : ℂ))⁻¹
  let E : ((Σ _ : Fin b, ↥K) → F) → ((Σ _ : Fin b, Fin u → Fin n) → F) :=
    fun x => (simCodePow C₀ K b 0).enc (Sum.elim x 0)
  have hEadd : ∀ x x', E (x + x') = E x + E x' := fun x x' => union_enc_add C₀ K b x x'
  have hEsub : ∀ x x', E (x - x') = E x - E x' := by
    intro x x'
    have := hEadd (x - x') x'
    rw [sub_add_cancel] at this
    rw [this]; abel
  let I : ((Σ _ : Fin b, Fin u → Fin n) → F) → ℂ := fun w => if w - E (xminPow b xmin w) ∈ (simCodePow C₀ K b 0).stab then s0 else 0
  -- the encoded state's entries
  have hσ : ∀ (w w' : (Σ _ : Fin b, Fin u → Fin n) → F) (r r' : Fin ℓ → F),
      (simCodePow C₀ K b 0).encodeExt (Fin ℓ) ρ 1 (Sum.elim w r) (Sum.elim w' r') =
        I w * (ρ (Sum.elim (xminPow b xmin w) r) (Sum.elim (xminPow b xmin w') r') * I w') := by
    intro w w' r r'
    rw [encodeExt_apply]
    simp only [mul_assoc]
    simp only [← Finset.mul_sum]
    rw [sum_iso C₀ K b xmin hxmin h0 w
      (fun x => ∑ x', ρ (Sum.elim x r) (Sum.elim x' r') * star ((simCodePow C₀ K b 0).isometry w' (Sum.elim x' 0)))]
    rw [sum_iso' C₀ K b xmin hxmin h0 w' (fun x' => ρ (Sum.elim (xminPow b xmin w) r) (Sum.elim x' r'))]
  -- the entries of the left-hand side
  have hL : ∀ y y' : ((Σ _ : Fin b, ↥K) ⊕ Fin ℓ) → F,
      tensorId (cfZMap (xminPow b xmin) ξ) (Fin ℓ) (tensorId (pauliSup a z a' z') (Fin ℓ)
        ((simCodePow C₀ K b 0).encodeExt (Fin ℓ) ρ 1)) y y' =
      ∑ v, if y ∘ Sum.inl = xminPow b xmin v ∧ y' ∘ Sum.inl = xminPow b xmin v then
        ξ v * (traceChar F (z ⬝ᵥ (v - a)) * (I (v - a) *
          (ρ (Sum.elim (xminPow b xmin (v - a)) (y ∘ Sum.inr)) (Sum.elim (xminPow b xmin (v + a')) (y' ∘ Sum.inr)) *
            I (v + a'))) * traceChar F (z' ⬝ᵥ v)) else 0 := by
    intro y y'
    rw [tensorId_apply, cfZMap_apply]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs with hv
    · congr 1
      show tensorId (pauliSup a z a' z') (Fin ℓ) ((simCodePow C₀ K b 0).encodeExt (Fin ℓ) ρ 1)
        (Sum.elim v (y ∘ Sum.inr)) (Sum.elim v (y' ∘ Sum.inr)) = _
      rw [tensorId_apply]
      have e1 : (Sum.elim v (y ∘ Sum.inr) : _ → F) ∘ Sum.inl = v := rfl
      have e2 : (Sum.elim v (y' ∘ Sum.inr) : _ → F) ∘ Sum.inl = v := rfl
      have e3 : (Sum.elim v (y ∘ Sum.inr) : _ → F) ∘ Sum.inr = y ∘ Sum.inr := rfl
      have e4 : (Sum.elim v (y' ∘ Sum.inr) : _ → F) ∘ Sum.inr = y' ∘ Sum.inr := rfl
      rw [e1, e2, e3, e4, pauliSup_diag]
      show traceChar F (z ⬝ᵥ (v - a)) * (simCodePow C₀ K b 0).encodeExt (Fin ℓ) ρ 1 (Sum.elim (v - a) (y ∘ Sum.inr))
        (Sum.elim (v + a') (y' ∘ Sum.inr)) * traceChar F (z' ⬝ᵥ v) = _
      rw [hσ]
    · rfl
  by_cases hcons : ∃ d0, E d0 - (a + a') ∈ (simCodePow C₀ K b 0).stab
  · obtain ⟨d0, hd0⟩ := hcons
    set abar := xminPow b xmin a with habar
    set a2 := d0 - abar with ha2
    have hd0' : (a + a') - E d0 ∈ (simCodePow C₀ K b 0).stab := by
      have := (simCodePow C₀ K b 0).stab.neg_mem hd0
      simpa using this
    have hgaa : xminPow b xmin (a + a') = d0 := by
      have := g_trans C₀ K b xmin hxmin 0 (a + a') d0 hd0'
      rw [zero_add, hg0, zero_add] at this
      exact this
    let ζb : ((Σ _ : Fin b, ↥K) → F) → ℂ := fun x => ∑ v,
      if x = xminPow b xmin v ∧ v - a - E (xminPow b xmin (v - a)) ∈ (simCodePow C₀ K b 0).stab then
        ξ v * (traceChar F (z ⬝ᵥ (v - a)) * traceChar F (z' ⬝ᵥ v)) else 0
    refine ⟨ζb, pauliSup abar 0 a2 0, ⟨abar, 0, a2, 0, rfl⟩, ?_, s0 * s0, ?_⟩
    · -- support
      rw [supSupp_pauliSup ((abar, 0), (a2, 0))]
      intro p hp
      simp only [σSup, σOp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Pi.zero_apply, ne_eq, not_true_eq_false, or_false] at hp ⊢
      intro hpB
      have hab : abar p = 0 := by
        show xmin (fun v => a ⟨p.1, v⟩) p.2 = 0
        rw [xmin_small C₀ K hD xmin hxmin dZ hdist _ (hs1 p.1 hpB)]
        rfl
      have hd : d0 p = 0 := by
        rw [← hgaa]
        show xmin (fun v => (a + a') ⟨p.1, v⟩) p.2 = 0
        rw [show (fun v => (a + a') ⟨p.1, v⟩) = (fun v => a ⟨p.1, v⟩ + a' ⟨p.1, v⟩) from rfl,
          xmin_small C₀ K hD xmin hxmin dZ hdist _ (hs2 p.1 hpB)]
        rfl
      rcases hp with hp | hp
      · exact hp hab
      · apply hp
        show d0 p - abar p = 0
        rw [hd, hab, sub_zero]
    · -- the identity
      ext y y'
      rw [hL, Matrix.smul_apply, tensorId_apply, LinearMap.comp_apply, cfZMap_apply]
      set kk := y ∘ Sum.inl
      set kk' := y' ∘ Sum.inl
      set r := y ∘ Sum.inr
      set r' := y' ∘ Sum.inr
      have hR : (∑ x, if kk = id x ∧ kk' = id x then ζb x *
          (pauliSup abar 0 a2 0 (blk ρ r r')) x x else 0) =
          if kk = kk' then ζb kk * ρ (Sum.elim (kk - abar) r) (Sum.elim (kk + a2) r') else 0 := by
        rw [Finset.sum_eq_single kk]
        · by_cases hk : kk = kk'
          · rw [if_pos ⟨rfl, hk.symm⟩, if_pos hk, pauliSup_X_diag]
            rfl
          · rw [if_neg (fun h => hk (h.1.trans h.2.symm)), if_neg hk]
        · intro x _ hx
          rw [if_neg (fun h => hx h.1.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hR]
      have hterm : ∀ v, (if kk = xminPow b xmin v ∧ kk' = xminPow b xmin v then
          ξ v * (traceChar F (z ⬝ᵥ (v - a)) * (I (v - a) *
            (ρ (Sum.elim (xminPow b xmin (v - a)) r) (Sum.elim (xminPow b xmin (v + a')) r') * I (v + a'))) *
              traceChar F (z' ⬝ᵥ v)) else 0) =
          if kk = kk' then s0 * s0 * ((if kk = xminPow b xmin v ∧ v - a - E (xminPow b xmin (v - a)) ∈ (simCodePow C₀ K b 0).stab then
            ξ v * (traceChar F (z ⬝ᵥ (v - a)) * traceChar F (z' ⬝ᵥ v)) else 0) *
              ρ (Sum.elim (kk - abar) r) (Sum.elim (kk + a2) r')) else 0 := by
        intro v
        by_cases hv : kk = xminPow b xmin v ∧ kk' = xminPow b xmin v
        · rw [if_pos hv, if_pos (hv.1.trans hv.2.symm)]
          by_cases hin : v - a - E (xminPow b xmin (v - a)) ∈ (simCodePow C₀ K b 0).stab
          · rw [if_pos ⟨hv.1, hin⟩]
            have hgv : xminPow b xmin v = abar + xminPow b xmin (v - a) := by
              have := g_trans C₀ K b xmin hxmin a (v - a) (xminPow b xmin (v - a)) hin
              rw [add_sub_cancel] at this
              exact this
            have hgv1 : xminPow b xmin (v - a) = kk - abar := by rw [hv.1, hgv]; abel
            have hgv2 : xminPow b xmin (v + a') = kk + a2 := by
              have := g_trans C₀ K b xmin hxmin (a + a') (v - a) (xminPow b xmin (v - a)) hin
              rw [hgaa] at this
              have e : a + a' + (v - a) = v + a' := by abel
              rw [e] at this
              rw [this, hgv1, ha2]; abel
            have hI1 : I (v - a) = s0 := if_pos hin
            have hI2 : I (v + a') = s0 := by
              show (if v + a' - E (xminPow b xmin (v + a')) ∈ (simCodePow C₀ K b 0).stab then s0 else 0) = s0
              rw [if_pos]
              have : v + a' - E (xminPow b xmin (v + a')) = (v - a - E (xminPow b xmin (v - a))) + ((a + a') - E d0) := by
                rw [show xminPow b xmin (v + a') = d0 + xminPow b xmin (v - a) by rw [hgv2, hgv1, ha2]; abel, hEadd]
                abel
              rw [this]
              exact (simCodePow C₀ K b 0).stab.add_mem hin hd0'
            rw [hI1, hI2, hgv1, hgv2]
            ring
          · have hI1 : I (v - a) = 0 := if_neg hin
            rw [hI1, if_neg (fun h => hin h.2)]
            ring
        · rw [if_neg hv]
          by_cases hk : kk = kk'
          · rw [if_pos hk, if_neg (fun h => hv ⟨h.1, hk ▸ h.1⟩)]
            ring
          · rw [if_neg hk]
      rw [Finset.sum_congr rfl (fun v _ => hterm v)]
      by_cases hk : kk = kk'
      · simp only [if_pos hk]
        rw [← Finset.mul_sum, ← Finset.sum_mul, smul_eq_mul]
      · simp only [if_neg hk, Finset.sum_const_zero, smul_zero]
  · -- inconsistent case: the left-hand side vanishes
    refine ⟨0, pauliSup 0 0 0 0, ⟨0, 0, 0, 0, rfl⟩, ?_, 0, ?_⟩
    · rw [supSupp_pauliSup ((0, 0), (0, 0))]
      intro p hp
      simp [σSup, σOp] at hp
    · ext y y'
      rw [hL, Matrix.smul_apply, zero_smul]
      apply Finset.sum_eq_zero
      intro v _
      split_ifs with hv
      · by_cases h1 : v - a - E (xminPow b xmin (v - a)) ∈ (simCodePow C₀ K b 0).stab
        · by_cases h2 : v + a' - E (xminPow b xmin (v + a')) ∈ (simCodePow C₀ K b 0).stab
          · exfalso
            apply hcons
            refine ⟨xminPow b xmin (v + a') - xminPow b xmin (v - a), ?_⟩
            have : E (xminPow b xmin (v + a') - xminPow b xmin (v - a)) - (a + a') =
                -((v + a' - E (xminPow b xmin (v + a'))) - (v - a - E (xminPow b xmin (v - a)))) := by
              rw [hEsub]; abel
            rw [this]
            exact (simCodePow C₀ K b 0).stab.neg_mem ((simCodePow C₀ K b 0).stab.sub_mem h2 h1)
          · have hI2 : I (v + a') = 0 := if_neg h2
            rw [hI2]; ring
        · have hI1 : I (v - a) = 0 := if_neg h1
          rw [hI1]; ring
      · rfl

end Main2


section Final
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma dPar_pos (n i : ℕ) (hn : 8 ≤ n) : 0 < dPar n i := by
  unfold dPar
  have : (0 : ℝ) < (n : ℝ) / 8 := by
    have : (8 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  positivity

lemma lamMax_le (u n : ℕ) (hu : 4 ≤ u) (hn : 8 ≤ n) : 2 * lamMax u n ≤ dPar n u := by
  unfold lamMax dPar
  have h1 : (1 : ℝ) ≤ (n : ℝ) / 8 := by
    rw [le_div_iff₀ (by norm_num)]
    have : (8 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hu' : u = (u - 2) + 2 := by omega
  have hpos : (0 : ℝ) ≤ ((n : ℝ) / 8) ^ (u - 2) := by positivity
  have h2 : ((n : ℝ) / 8) ^ (u - 2) ≤ ((n : ℝ) / 8) ^ u := by
    conv_rhs => rw [hu', pow_add]
    have : (1 : ℝ) ≤ ((n : ℝ) / 8) ^ 2 := one_le_pow₀ h1
    nlinarith
  linarith

lemma block_small {u n b : ℕ} (Bin : Finset (Fin b)) (S : Finset (Σ _ : Fin b, Fin u → Fin n))
    (hS : IsAvoiding (blockBad b Bin fun _ => lamMax u n) S) (i : Fin b) (hi : i ∈ Bin) :
    (((Finset.univ : Finset (Fin u → Fin n)).filter (fun v => (⟨i, v⟩ : Σ _ : Fin b, Fin u → Fin n) ∈ S)).card : ℝ) <
      lamMax u n := by
  by_contra hcon
  push_neg at hcon
  set e := (Finset.univ : Finset (Fin u → Fin n)).filter
    (fun v => (⟨i, v⟩ : Σ _ : Fin b, Fin u → Fin n) ∈ S)
  apply hS (e.map (Function.Embedding.sigmaMk i))
  · show e.map (Function.Embedding.sigmaMk i) ∈ ⋃ j, (fun e => e.map (Function.Embedding.sigmaMk j)) ''
      (if j ∈ Bin then atLeast (allSubsets (Fin u → Fin n)) ((fun _ => lamMax u n) j) else ∅)
    rw [Set.mem_iUnion]
    refine ⟨i, e, ?_, rfl⟩
    rw [if_pos hi]
    exact ⟨Set.mem_univ _, hcon⟩
  · intro p hp
    rw [Finset.mem_map] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    simp only [e, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hv

lemma hamming_le_filter {V : Type} [Fintype V] [DecidableEq V] (f : V → F) (T : Finset V)
    (h : ∀ v, f v ≠ 0 → v ∈ T) : hammingNorm f ≤ T.card := by
  unfold hammingNorm
  apply Finset.card_le_card
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  exact h v hv

end Final

end C710

theorem solution (η : ℝ) (hη : 0 < η) (hfill : HasFillingBound η)
    {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F'] [DecidableEq F']
    [Algebra F F'] (u n : ℕ) (hu : 4 ≤ u) (hn : 8 ≤ n)
    (q₀ : ℕ) (hq₀ : IsPrimePow q₀) (hq₀n : n ≤ q₀) (n' : Fin u → ℕ) (hn' : ∀ i, n ≤ n' i)
    (hF : Fintype.card F = q₀ ^ ∏ i, n' i) (κ : ℕ) (hF' : Fintype.card F' = Fintype.card F ^ κ)
    (hκ : (κ : ℝ) ≤ (((n / 8 : ℕ) : ℝ) ^ u) ^ ((1 : ℝ) / 3) / 4)
    (𝒞 : Fin u → Set (EncodedCode F (Fin n) (Fin (n / 8)) Empty)) (hsuit : IsSuitableFT 𝒞 (dPar n))
    (K₀' : Type) [Fintype K₀'] [DecidableEq K₀']
    (C₀ : EncodedCode F (Fin u → Fin n) (Fin u → Fin (n / 8)) K₀') (hC₀ : InFam 𝒞 id C₀)
    (K : Finset (Fin u → Fin (n / 8))) (hK : K.card = κ) (φ : (↥K → F) ≃ₗ[F] F')
    (b : ℕ) (Bin : Finset (Fin b))
    (xmin : ((Fin u → Fin n) → F) → (↥K → F)) (hxmin : IsXmin (restrictCode C₀ K) xmin)
    (ℓ : ℕ) (ρ : AdvFTQC.Gadgets.Op F ((Σ _ : Fin b, ↥K) ⊕ Fin ℓ))
    (P : AdvFTQC.Gadgets.SupOp F (Σ _ : Fin b, Fin u → Fin n) (Σ _ : Fin b, Fin u → Fin n)) (hP : AdvFTQC.Gadgets.IsPauliSup P)
    (hPa : IsAvoiding (blockBad b Bin fun _ => lamMax u n) (AdvFTQC.Gadgets.supSupp P))
    (ζs : Fin b → ((Fin u → Fin n) → F) → ℂ) :
    ∃ (ζb : ((Σ _ : Fin b, ↥K) → F) → ℂ) (Lb : AdvFTQC.Gadgets.SupOp F (Σ _ : Fin b, ↥K) (Σ _ : Fin b, ↥K)),
      AdvFTQC.Gadgets.IsPauliSup Lb ∧ AdvFTQC.Gadgets.supSupp Lb ⊆ Finset.univ.filter (fun p => p.1 ∉ Bin) ∧ ∃ c : ℂ,
        AdvFTQC.Gadgets.tensorId (cfZMap (xminPow b xmin) (fun y => ∏ i, ζs i (fun v => y ⟨i, v⟩))) (Fin ℓ) (AdvFTQC.Gadgets.tensorId P (Fin ℓ) ((simCodePow C₀ K b 0).encodeExt (Fin ℓ) ρ 1)) =
          c • AdvFTQC.Gadgets.tensorId (cfZMap id ζb ∘ₗ Lb) (Fin ℓ) ρ := by
  obtain ⟨a, z, a', z', rfl⟩ := hP
  have hD : C₀.IsCSSEncoding := by
    obtain ⟨Ci, hCi, h1, h2, h3, h4⟩ := hC₀
    exact h3
  have hdist : ∀ w, w ∈ C₀.CZ → w ∉ dual C₀.CX → dPar n u ≤ hammingNorm w :=
    fun w hw1 hw2 => C710.weight_bound (by omega) 𝒞 hsuit C₀ hC₀ w hw1 hw2
  have hsupp := C710.supSupp_pauliSup ((a, z), (a', z'))
  have hlam := C710.lamMax_le u n hu hn
  have hs1 : ∀ i ∈ Bin, 2 * (hammingNorm (fun v => a ⟨i, v⟩) : ℝ) < dPar n u := by
    intro i hi
    have h1 := C710.block_small Bin _ hPa i hi
    have h2 : hammingNorm (fun v => a ⟨i, v⟩) ≤ ((Finset.univ : Finset (Fin u → Fin n)).filter
        (fun v => (⟨i, v⟩ : Σ _ : Fin b, Fin u → Fin n) ∈
          AdvFTQC.Gadgets.supSupp (AdvFTQC.Gadgets.pauliSup a z a' z'))).card := by
      apply C710.hamming_le_filter
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hsupp]
      simp only [C710.σSup, C710.σOp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact Or.inl (Or.inl hv)
    have h3 := (Nat.cast_le (α := ℝ)).2 h2
    linarith
  have hs2 : ∀ i ∈ Bin, 2 * (hammingNorm (fun v => a ⟨i, v⟩ + a' ⟨i, v⟩) : ℝ) < dPar n u := by
    intro i hi
    have h1 := C710.block_small Bin _ hPa i hi
    have h2 : hammingNorm (fun v => a ⟨i, v⟩ + a' ⟨i, v⟩) ≤
        ((Finset.univ : Finset (Fin u → Fin n)).filter
        (fun v => (⟨i, v⟩ : Σ _ : Fin b, Fin u → Fin n) ∈
          AdvFTQC.Gadgets.supSupp (AdvFTQC.Gadgets.pauliSup a z a' z'))).card := by
      apply C710.hamming_le_filter
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hsupp]
      simp only [C710.σSup, C710.σOp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      by_cases ha : a ⟨i, v⟩ = 0
      · right; left
        intro ha'
        apply hv
        rw [ha, ha', add_zero]
      · exact Or.inl (Or.inl ha)
    have h3 := (Nat.cast_le (α := ℝ)).2 h2
    linarith
  exact C710.main710 C₀ hD K b Bin xmin hxmin (dPar n u) hdist (C710.dPar_pos n u hn) ℓ ρ
    a z a' z' hs1 hs2 _
