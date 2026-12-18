-- Prove2me | solution 1 for AdvFTQC.Gadgets.lemma_3_30
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:43:22.694127+00:00
-- url     : https://prove2.me/submissions/a138d635-2f2e-4493-b9f5-bc4a4af2c707

import Mathlib
import Definitions.hex_ad.hex_b8.Def_AdvFTQC_Gadgets_FaultTolerance

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

open scoped BigOperators Matrix

open AdvFTQC.Gadgets

namespace L317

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

end L317

namespace G330

open L317

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Basic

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

/-- Every superoperator is a combination of Pauli superoperators supported in its support. -/
lemma supSupp_decomp {X : Type} [Fintype X] [DecidableEq X] (O : SupOp F X X) :
    ∀ P, (bSup : Module.Basis _ ℂ (SupOp F X X)).repr O P ≠ 0 → σSup P ⊆ supSupp O := by
  classical
  intro P hP
  have h := supp_formula (bSup : Module.Basis _ ℂ (SupOp F X X)) σSup (fun v S => SupSuppIn v S)
    (fun v S => supSuppIn_iff S v) O ((bSup : Module.Basis _ ℂ (SupOp F X X)).repr O)
    ((bSup : Module.Basis _ ℂ (SupOp F X X)).sum_repr O).symm
  unfold supSupp
  rw [h]
  intro x hx
  rw [Finset.mem_biUnion]
  exact ⟨P, by simp [hP], hx⟩

lemma sum_sumArrow {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {M : Type} [AddCommMonoid M] (f : ((X ⊕ Y) → F) → M) :
    ∑ z, f z = ∑ z1 : X → F, ∑ z2 : Y → F, f (Sum.elim z1 z2) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow X Y F) _ _
    (fun z => by simp [Equiv.sumArrowEquivProdArrow])).trans rfl

lemma liouville_ofLiouville {X Y : Type} [Fintype X] [DecidableEq X]
    (L : Matrix ((Y → F) × (Y → F)) ((X → F) × (X → F)) ℂ) : liouville (ofLiouville L) = L := by
  ext yy xx
  simp only [liouville, ofLiouville, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.single_apply]
  rw [Finset.sum_eq_single xx.1]
  · rw [Finset.sum_eq_single xx.2]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro c _
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma sup_apply_eq {X Y : Type} [Fintype X] [DecidableEq X] (O : SupOp F X Y) (Z : Op F X)
    (y y' : Y → F) : O Z y y' = ∑ w, ∑ w', liouville O (y, y') (w, w') * Z w w' := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single Z]
  rw [map_sum]
  simp only [Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun w' _ => ?_))
  rw [show Matrix.single w w' (Z w w') = (Z w w') • Matrix.single w w' (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]]
  rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rfl

lemma liouville_supSum {X₁ Y₁ X₂ Y₂ : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂]
    [DecidableEq X₂] (G : SupOp F X₁ Y₁) (H : SupOp F X₂ Y₂) (yy xx) :
    liouville (supSum G H) yy xx =
      liouville G (yy.1 ∘ Sum.inl, yy.2 ∘ Sum.inl) (xx.1 ∘ Sum.inl, xx.2 ∘ Sum.inl) *
        liouville H (yy.1 ∘ Sum.inr, yy.2 ∘ Sum.inr) (xx.1 ∘ Sum.inr, xx.2 ∘ Sum.inr) := by
  have := liouville_ofLiouville (F := F) (X := X₁ ⊕ X₂) (Y := Y₁ ⊕ Y₂) (fun yy xx =>
    liouville G (yy.1 ∘ Sum.inl, yy.2 ∘ Sum.inl) (xx.1 ∘ Sum.inl, xx.2 ∘ Sum.inl) *
      liouville H (yy.1 ∘ Sum.inr, yy.2 ∘ Sum.inr) (xx.1 ∘ Sum.inr, xx.2 ∘ Sum.inr))
  exact congrFun (congrFun this yy) xx

end Basic

section Prod

variable {N A L : Type} [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A]
  [Fintype L] [DecidableEq L]

def nl (y : ((N ⊕ A) ⊕ L) → F) : (N ⊕ L) → F := Sum.elim (y ∘ Sum.inl ∘ Sum.inl) (y ∘ Sum.inr)
def aa (y : ((N ⊕ A) ⊕ L) → F) : A → F := y ∘ Sum.inl ∘ Sum.inr

def prodOp (X : Op F (N ⊕ L)) (Y : Op F A) : Op F ((N ⊕ A) ⊕ L) :=
  Matrix.of fun y y' => X (nl y) (nl y') * Y (aa y) (aa y')

def raE : (((N ⊕ A) ⊕ L) → F) ≃ (((N ⊕ L) → F) × (A → F)) where
  toFun x := (nl x, aa x)
  invFun p := Sum.elim (Sum.elim (p.1 ∘ Sum.inl) p.2) (p.1 ∘ Sum.inr)
  left_inv x := by
    funext z
    rcases z with (n | a) | l <;> rfl
  right_inv p := by
    obtain ⟨u, a⟩ := p
    ext z
    · cases z <;> rfl
    · rfl

lemma sum_ra {M : Type} [AddCommMonoid M] (h : ((N ⊕ L) → F) → (A → F) → M) :
    ∑ x : ((N ⊕ A) ⊕ L) → F, h (nl x) (aa x) = ∑ u, ∑ a, h u a := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (raE (F := F) (N := N) (A := A) (L := L)) _ _ (fun x => rfl)

lemma liouville_id' (zz ww : (L → F) × (L → F)) :
    liouville (LinearMap.id : SupOp F L L) zz ww = if ww.1 = zz.1 ∧ ww.2 = zz.2 then 1 else 0 := by
  show (Matrix.single ww.1 ww.2 (1 : ℂ)) zz.1 zz.2 = _
  rw [Matrix.single_apply]

lemma tensorId_apply' {X : Type} [Fintype X] [DecidableEq X] (G : SupOp F X X) (Z : Op F (X ⊕ L))
    (y y' : (X ⊕ L) → F) :
    tensorId G L Z y y' = ∑ x, ∑ x', liouville G (y ∘ Sum.inl, y' ∘ Sum.inl)
      (x ∘ Sum.inl, x' ∘ Sum.inl) *
        (if x ∘ Sum.inr = y ∘ Sum.inr ∧ x' ∘ Sum.inr = y' ∘ Sum.inr then 1 else 0) * Z x x' := by
  show (∑ x, ∑ x', liouville G (y ∘ Sum.inl, y' ∘ Sum.inl) (x ∘ Sum.inl, x' ∘ Sum.inl) *
      liouville (LinearMap.id : SupOp F L L) (y ∘ Sum.inr, y' ∘ Sum.inr)
        (x ∘ Sum.inr, x' ∘ Sum.inr) * Z x x') = _
  simp only [liouville_id']

lemma sum_ra2 {M : Type} [AddCommMonoid M]
    (f : ((N ⊕ L) → F) → (A → F) → ((N ⊕ L) → F) → (A → F) → M) :
    ∑ x : ((N ⊕ A) ⊕ L) → F, ∑ x' : ((N ⊕ A) ⊕ L) → F, f (nl x) (aa x) (nl x') (aa x') =
      ∑ u, ∑ a, ∑ u', ∑ a', f u a u' a' := by
  have h1 : ∀ u a, ∑ x' : ((N ⊕ A) ⊕ L) → F, f u a (nl x') (aa x') = ∑ u', ∑ a', f u a u' a' :=
    fun u a => sum_ra (f u a)
  calc ∑ x : ((N ⊕ A) ⊕ L) → F, ∑ x' : ((N ⊕ A) ⊕ L) → F, f (nl x) (aa x) (nl x') (aa x')
      = ∑ x : ((N ⊕ A) ⊕ L) → F, ∑ u', ∑ a', f (nl x) (aa x) u' a' := by simp only [h1]
    _ = _ := sum_ra (fun u a => ∑ u', ∑ a', f u a u' a')

lemma prod_step (G : SupOp F N N) (H : SupOp F A A) (X : Op F (N ⊕ L)) (Y : Op F A) :
    tensorId (supSum G H) L (prodOp X Y) = prodOp (tensorId G L X) (H Y) := by
  ext y y'
  rw [tensorId_apply']
  simp only [liouville_supSum]
  set Φ : ((N ⊕ L) → F) → ((N ⊕ L) → F) → ℂ := fun u u' =>
    liouville G ((nl y) ∘ Sum.inl, (nl y') ∘ Sum.inl) (u ∘ Sum.inl, u' ∘ Sum.inl) *
      (if u ∘ Sum.inr = (nl y) ∘ Sum.inr ∧ u' ∘ Sum.inr = (nl y') ∘ Sum.inr then 1 else 0) *
        X u u' with hΦ
  set Ψ : (A → F) → (A → F) → ℂ := fun a a' => liouville H (aa y, aa y') (a, a') * Y a a'
    with hΨ
  have hfac : ∀ x x' : ((N ⊕ A) ⊕ L) → F,
      liouville G ((y ∘ Sum.inl) ∘ Sum.inl, (y' ∘ Sum.inl) ∘ Sum.inl)
          ((x ∘ Sum.inl) ∘ Sum.inl, (x' ∘ Sum.inl) ∘ Sum.inl) *
        liouville H ((y ∘ Sum.inl) ∘ Sum.inr, (y' ∘ Sum.inl) ∘ Sum.inr)
          ((x ∘ Sum.inl) ∘ Sum.inr, (x' ∘ Sum.inl) ∘ Sum.inr) *
        (if x ∘ Sum.inr = y ∘ Sum.inr ∧ x' ∘ Sum.inr = y' ∘ Sum.inr then 1 else 0) *
        prodOp X Y x x' = Φ (nl x) (nl x') * Ψ (aa x) (aa x') := by
    intro x x'
    simp only [hΦ, hΨ, prodOp, Matrix.of_apply]
    rw [show (nl x) ∘ Sum.inr = x ∘ Sum.inr from rfl, show (nl y) ∘ Sum.inr = y ∘ Sum.inr from rfl,
      show (nl x') ∘ Sum.inr = x' ∘ Sum.inr from rfl,
      show (nl y') ∘ Sum.inr = y' ∘ Sum.inr from rfl]
    have e1 : ∀ z : ((N ⊕ A) ⊕ L) → F, (nl z) ∘ Sum.inl = (z ∘ Sum.inl) ∘ Sum.inl := fun z => rfl
    have e2 : ∀ z : ((N ⊕ A) ⊕ L) → F, aa z = (z ∘ Sum.inl) ∘ Sum.inr := fun z => rfl
    simp only [e1, e2]
    ring
  simp only [hfac]
  have h2 := sum_ra2 (M := ℂ) (N := N) (A := A) (L := L) (fun u a u' a' => Φ u u' * Ψ a a')
  try simp only [] at h2
  rw [h2]
  have hR : prodOp (tensorId G L X) (H Y) y y' =
      (∑ u, ∑ u', Φ u u') * (∑ a, ∑ a', Ψ a a') := by
    simp only [prodOp, Matrix.of_apply]
    rw [tensorId_apply', sup_apply_eq H Y (aa y) (aa y')]
  rw [hR, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun a _ => ?_))
  rw [Finset.sum_mul_sum]

end Prod

section Prod2

variable {N A L : Type} [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A]
  [Fintype L] [DecidableEq L]

def zeroA : Op F A := Matrix.of fun y y' => if y = 0 ∧ y' = 0 then 1 else 0

lemma comp_e' {J : Type} (e : J ↪ N) (y : ((N ⊕ A) ⊕ L) → F) :
    y ∘ ((e.trans Function.Embedding.inl).sumMap (Function.Embedding.refl L)) =
      (nl y) ∘ (e.sumMap (Function.Embedding.refl L)) := by
  funext z
  cases z <;> rfl

lemma range_e'_iff {J : Type} (e : J ↪ N) (v : (N ⊕ A) ⊕ L) :
    v ∈ Set.range ((e.trans Function.Embedding.inl).sumMap (Function.Embedding.refl L)) ↔
      match v with
      | Sum.inl (Sum.inl n) => n ∈ Set.range e
      | Sum.inl (Sum.inr _) => False
      | Sum.inr _ => True := by
  constructor
  · rintro ⟨z, rfl⟩
    cases z with
    | inl j => exact ⟨j, rfl⟩
    | inr l => trivial
  · intro h
    rcases v with (n | a) | l
    · obtain ⟨j, rfl⟩ := h
      exact ⟨Sum.inl j, rfl⟩
    · exact h.elim
    · exact ⟨Sum.inr l, rfl⟩

lemma range_e''_iff {J : Type} (e : J ↪ N) (w : N ⊕ L) :
    w ∈ Set.range (e.sumMap (Function.Embedding.refl L)) ↔
      match w with
      | Sum.inl n => n ∈ Set.range e
      | Sum.inr _ => True := by
  constructor
  · rintro ⟨z, rfl⟩
    cases z with
    | inl j => exact ⟨j, rfl⟩
    | inr l => trivial
  · intro h
    rcases w with n | l
    · obtain ⟨j, rfl⟩ := h
      exact ⟨Sum.inl j, rfl⟩
    · exact ⟨Sum.inr l, rfl⟩

/-- Conditions off the range of `e'` split into conditions off the range of `e''` and on `A`. -/
lemma off_range_iff {J : Type} (e : J ↪ N) (P : F → F → Prop) (y y' : ((N ⊕ A) ⊕ L) → F) :
    (∀ v, v ∉ Set.range ((e.trans Function.Embedding.inl).sumMap (Function.Embedding.refl L)) →
      P (y v) (y' v)) ↔
    (∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → P (nl y w) (nl y' w)) ∧
      (∀ a, P (aa y a) (aa y' a)) := by
  constructor
  · intro h
    refine ⟨fun w hw => ?_, fun a => ?_⟩
    · rcases w with n | l
      · apply h (Sum.inl (Sum.inl n))
        rw [range_e'_iff]
        rw [range_e''_iff] at hw
        exact hw
      · exact absurd ((range_e''_iff e (Sum.inr l)).mpr trivial) hw
    · apply h (Sum.inl (Sum.inr a))
      rw [range_e'_iff]
      exact id
  · rintro ⟨h1, h2⟩ v hv
    rcases v with (n | a) | l
    · apply h1 (Sum.inl n)
      rw [range_e''_iff]
      rw [range_e'_iff] at hv
      exact hv
    · exact h2 a
    · exact absurd ((range_e'_iff e (Sum.inr l)).mpr trivial) hv

lemma prod_embed {J : Type} [Fintype J] [DecidableEq J] (e : J ↪ N) (σ : Op F (J ⊕ L)) :
    embedZero ((e.trans Function.Embedding.inl).sumMap (Function.Embedding.refl L)) σ =
      prodOp (embedZero (e.sumMap (Function.Embedding.refl L)) σ) (zeroA (A := A)) := by
  classical
  ext y y'
  simp only [embedZero, prodOp, zeroA, Matrix.of_apply, comp_e']
  have hc := off_range_iff (L := L) (A := A) e (fun p q => p = 0 ∧ q = 0) y y'
  try simp only at hc
  have hA : (∀ a, aa y a = 0 ∧ aa y' a = 0) ↔ (aa y = 0 ∧ aa y' = 0) := by
    constructor
    · intro h
      exact ⟨funext fun a => (h a).1, funext fun a => (h a).2⟩
    · rintro ⟨h1, h2⟩ a
      exact ⟨congrFun h1 a, congrFun h2 a⟩
  by_cases h1 : ∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) →
      nl y w = 0 ∧ nl y' w = 0
  · by_cases h2 : aa y = 0 ∧ aa y' = 0
    · rw [if_pos (hc.mpr ⟨h1, hA.mpr h2⟩), if_pos h1, if_pos h2]
      ring
    · rw [if_neg (fun h => h2 (hA.mp (hc.mp h).2)), if_neg h2]
      ring
  · rw [if_neg (fun h => h1 (hc.mp h).1), if_neg h1]
    ring

set_option maxHeartbeats 1000000 in
lemma prod_ptrace {J : Type} [Fintype J] [DecidableEq J] (e : J ↪ N) (X : Op F (N ⊕ L))
    (Y : Op F A) :
    ptraceTo ((e.trans Function.Embedding.inl).sumMap (Function.Embedding.refl L)) (prodOp X Y) =
      Matrix.trace Y • ptraceTo (e.sumMap (Function.Embedding.refl L)) X := by
  classical
  ext b b'
  simp only [ptraceTo, prodOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, comp_e']
  have hc : ∀ y y' : ((N ⊕ A) ⊕ L) → F, (∀ v, v ∉ Set.range ((e.trans Function.Embedding.inl).sumMap
      (Function.Embedding.refl L)) → y v = y' v) ↔
      (∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → nl y w = nl y' w) ∧
        aa y = aa y' := by
    intro y y'
    rw [off_range_iff (L := L) (A := A) e (fun p q => p = q) y y']
    exact ⟨fun h => ⟨h.1, funext h.2⟩, fun h => ⟨h.1, fun a => congrFun h.2 a⟩⟩
  have hsum := sum_ra2 (M := ℂ) (N := N) (A := A) (L := L) (fun u a u' a' =>
    if (u ∘ e.sumMap (Function.Embedding.refl L) = b ∧ u' ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
      ∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → u w = u' w) ∧ a = a'
    then X u u' * Y a a' else 0)
  have hpt : ∀ y y' : ((N ⊕ A) ⊕ L) → F,
      (if (nl y) ∘ e.sumMap (Function.Embedding.refl L) = b ∧
        (nl y') ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
        ∀ v, v ∉ Set.range ((e.trans Function.Embedding.inl).sumMap (Function.Embedding.refl L)) →
          y v = y' v then X (nl y) (nl y') * Y (aa y) (aa y') else 0) =
      (if ((nl y) ∘ e.sumMap (Function.Embedding.refl L) = b ∧
        (nl y') ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
        ∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → nl y w = nl y' w) ∧ aa y = aa y'
      then X (nl y) (nl y') * Y (aa y) (aa y') else 0) := by
    intro y y'
    have hiff : ((nl y) ∘ e.sumMap (Function.Embedding.refl L) = b ∧
        (nl y') ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
        ∀ v, v ∉ Set.range ((e.trans Function.Embedding.inl).sumMap (Function.Embedding.refl L)) →
          y v = y' v) ↔ (((nl y) ∘ e.sumMap (Function.Embedding.refl L) = b ∧
        (nl y') ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
        ∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → nl y w = nl y' w) ∧
          aa y = aa y') := by
      rw [hc y y']
      tauto
    by_cases h : (nl y) ∘ e.sumMap (Function.Embedding.refl L) = b ∧
        (nl y') ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
        ∀ v, v ∉ Set.range ((e.trans Function.Embedding.inl).sumMap (Function.Embedding.refl L)) →
          y v = y' v
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  simp only [hpt]
  rw [hsum]
  have hcol : ∀ (u : (N ⊕ L) → F) (a : A → F) (u' : (N ⊕ L) → F),
      ∑ a' : A → F, (if (u ∘ e.sumMap (Function.Embedding.refl L) = b ∧
        u' ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
        ∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → u w = u' w) ∧ a = a'
        then X u u' * Y a a' else 0) =
      (if u ∘ e.sumMap (Function.Embedding.refl L) = b ∧
        u' ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
        ∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → u w = u' w
        then X u u' else 0) * Y a a := by
    intro u a u'
    rw [Finset.sum_eq_single a]
    · by_cases hC : u ∘ e.sumMap (Function.Embedding.refl L) = b ∧
          u' ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
          ∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → u w = u' w
      · rw [if_pos ⟨hC, rfl⟩, if_pos hC]
      · rw [if_neg (fun h => hC h.1), if_neg hC, zero_mul]
    · intro a' _ ha'
      rw [if_neg (fun h => ha' h.2.symm)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [hcol]
  rw [Matrix.trace, mul_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u' _ => Finset.sum_congr rfl (fun a _ => ?_))
  rw [Matrix.diag_apply]
  by_cases hC : u ∘ e.sumMap (Function.Embedding.refl L) = b ∧
      u' ∘ e.sumMap (Function.Embedding.refl L) = b' ∧
      ∀ w, w ∉ Set.range (e.sumMap (Function.Embedding.refl L)) → u w = u' w
  · rw [if_pos hC, if_pos hC]
  · rw [if_neg hC, if_neg hC]

end Prod2

section RunProd

variable {N I O M A : Type} {T : ℕ} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O] [Fintype A] [DecidableEq A] {L : Type} [Fintype L] [DecidableEq L]

lemma run_prod (Q : Circuit F N I O M T) (G : Fin T → SupOp F N N) (H : Fin T → SupOp F A A)
    (ζ : M → ℂ) (σ : Op F (I ⊕ L)) :
    ∃ c : ℂ, (Q.withAncilla A).corruptedRun (fun t => supSum (G t) (H t)) ζ L σ =
      c • Q.corruptedRun G ζ L σ := by
  classical
  let H' : Fin T → SupOp F A A := fun t => if t.val = 0 then initZ A else LinearMap.id
  have hstep : ∀ t, (Q.withAncilla A).step t ζ = supSum (Q.step t ζ) (H' t) := by
    intro t
    simp only [Circuit.withAncilla, H']
    split_ifs <;> rfl
  have hfold : ∀ (l : List (Fin T)) (X : Op F (N ⊕ L)) (Y : Op F A),
      l.foldl (fun Z t => tensorId (supSum (G t) (H t)) L
        (tensorId ((Q.withAncilla A).step t ζ) L Z)) (prodOp X Y) =
      prodOp (l.foldl (fun Z t => tensorId (G t) L (tensorId (Q.step t ζ) L Z)) X)
        (l.foldl (fun Z t => H t (H' t Z)) Y) := by
    intro l
    induction l with
    | nil => intro X Y; rfl
    | cons t l ih =>
      intro X Y
      simp only [List.foldl_cons]
      rw [hstep, prod_step, prod_step, ih]
  refine ⟨Matrix.trace ((List.finRange T).foldl (fun Z t => H t (H' t Z)) (zeroA (A := A))), ?_⟩
  unfold Circuit.corruptedRun
  show ptraceTo ((Q.outE.trans Function.Embedding.inl).sumMap (Function.Embedding.refl L))
      ((List.finRange T).foldl (fun Z t => tensorId (supSum (G t) (H t)) L
        (tensorId ((Q.withAncilla A).step t ζ) L Z))
        (embedZero ((Q.inE.trans Function.Embedding.inl).sumMap (Function.Embedding.refl L)) σ)) = _
  rw [prod_embed, hfold, prod_ptrace]

end RunProd

section Decomp

variable {N A : Type} [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A]

lemma liouville_sandwich' {X : Type} [Fintype X] [DecidableEq X] (P R : Op F X)
    (zz ww : (X → F) × (X → F)) :
    liouville (sandwich P R) zz ww = P zz.1 ww.1 * R ww.2 zz.2 := by
  show ((P * (Matrix.single ww.1 ww.2 (1 : ℂ) * R) : Op F X)) zz.1 zz.2 = _
  exact mul_single_mul P R _ _ _ _

lemma supSum_sandwich (P R : Op F N) (S U : Op F A) :
    supSum (sandwich P R) (sandwich S U) = sandwich (opSum P S) (opSum R U) := by
  apply LinearMap.ext
  intro Z
  ext y y'
  rw [sup_apply_eq]
  simp only [liouville_supSum, liouville_sandwich']
  show _ = (opSum P S * (Z * opSum R U)) y y'
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  simp only [opSum, Matrix.of_apply]
  ring

lemma opSum_pauli' (a b : N → F) (a' b' : A → F) :
    opSum (pauli a b) (pauli a' b') = pauli (Sum.elim a a') (Sum.elim b b') := by
  ext y x
  simp only [opSum, Matrix.of_apply, pauli_apply]
  have hdot : Sum.elim b b' ⬝ᵥ x = b ⬝ᵥ (x ∘ Sum.inl) + b' ⬝ᵥ (x ∘ Sum.inr) := by
    simp [dotProduct, Fintype.sum_sum_type]
  by_cases h1 : y ∘ Sum.inl = x ∘ Sum.inl + a
  · by_cases h2 : y ∘ Sum.inr = x ∘ Sum.inr + a'
    · have h : y = x + Sum.elim a a' := by
        funext z
        cases z with
        | inl v => exact congrFun h1 v
        | inr w => exact congrFun h2 w
      rw [if_pos h1, if_pos h2, if_pos h, hdot, traceChar_add]
    · have h : ¬ y = x + Sum.elim a a' := by
        intro h
        apply h2
        funext w
        have := congrFun h (Sum.inr w)
        simpa using this
      rw [if_neg h2, if_neg h, mul_zero]
  · have h : ¬ y = x + Sum.elim a a' := by
      intro h
      apply h1
      funext v
      have := congrFun h (Sum.inl v)
      simpa using this
    rw [if_neg h1, if_neg h, zero_mul]

lemma pauliSup_split_sum (a b a' b' : (N ⊕ A) → F) :
    pauliSup a b a' b' = supSum (pauliSup (a ∘ Sum.inl) (b ∘ Sum.inl) (a' ∘ Sum.inl) (b' ∘ Sum.inl))
      (pauliSup (a ∘ Sum.inr) (b ∘ Sum.inr) (a' ∘ Sum.inr) (b' ∘ Sum.inr)) := by
  unfold pauliSup
  rw [supSum_sandwich, opSum_pauli', opSum_pauli', Sum.elim_comp_inl_inr, Sum.elim_comp_inl_inr,
    Sum.elim_comp_inl_inr, Sum.elim_comp_inl_inr]

/-- The building blocks of an extended fault: Pauli on `N` (supported in `S`) tensor Pauli on `A`. -/
def blocks (S : Finset N) : Set (SupOp F (N ⊕ A) (N ⊕ A)) :=
  {O | ∃ (P : ((N → F) × (N → F)) × ((N → F) × (N → F)))
      (R : ((A → F) × (A → F)) × ((A → F) × (A → F))),
      σSup P ⊆ S ∧ O = supSum (pauliSup P.1.1 P.1.2 P.2.1 P.2.2) (pauliSup R.1.1 R.1.2 R.2.1 R.2.2)}

lemma mem_span_blocks (O : SupOp F (N ⊕ A) (N ⊕ A)) :
    O ∈ Submodule.span ℂ (blocks (A := A)
      (Finset.univ.filter fun v : N => (Sum.inl v : N ⊕ A) ∈ supSupp O)) := by
  classical
  set Sset := blocks (F := F) (A := A)
    (Finset.univ.filter fun v : N => (Sum.inl v : N ⊕ A) ∈ supSupp O) with hS
  have key : (∑ P, (bSup : Module.Basis _ ℂ (SupOp F (N ⊕ A) (N ⊕ A))).repr O P •
      (bSup : Module.Basis _ ℂ (SupOp F (N ⊕ A) (N ⊕ A))) P) ∈ Submodule.span ℂ Sset := by
    apply Submodule.sum_mem
    intro P _
    by_cases hP : (bSup : Module.Basis _ ℂ (SupOp F (N ⊕ A) (N ⊕ A))).repr O P = 0
    · rw [hP, zero_smul]
      exact Submodule.zero_mem _
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      have hsub := supSupp_decomp O P hP
      refine ⟨((P.1.1 ∘ Sum.inl, P.1.2 ∘ Sum.inl), (P.2.1 ∘ Sum.inl, P.2.2 ∘ Sum.inl)),
        ((P.1.1 ∘ Sum.inr, P.1.2 ∘ Sum.inr), (P.2.1 ∘ Sum.inr, P.2.2 ∘ Sum.inr)), ?_, ?_⟩
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply hsub
        simp only [σSup, σOp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.comp_apply] at hv ⊢
        exact hv
      · rw [bSup_apply, pauliSup_split_sum]
  rwa [Module.Basis.sum_repr] at key

end Decomp

section Multi

variable {N' I O M : Type} {T : ℕ} [Fintype N'] [DecidableEq N'] [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O] {L : Type} [Fintype L] [DecidableEq L]

lemma tensorId_add' {X : Type} [Fintype X] [DecidableEq X] (O₁ O₂ : SupOp F X X) :
    tensorId (O₁ + O₂) L = tensorId O₁ L + tensorId O₂ L := by
  apply LinearMap.ext
  intro ρ
  ext y y'
  simp only [tensorId, supSum, ofLiouville, liouville, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, LinearMap.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma tensorId_smul' {X : Type} [Fintype X] [DecidableEq X] (c : ℂ) (O : SupOp F X X) :
    tensorId (c • O) L = c • tensorId O L := by
  apply LinearMap.ext
  intro ρ
  ext y y'
  simp only [tensorId, supSum, ofLiouville, liouville, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
  ring

lemma tensorId_zero' {X : Type} [Fintype X] [DecidableEq X] :
    tensorId (0 : SupOp F X X) L = 0 := by
  have := tensorId_smul' (L := L) (0 : ℂ) (0 : SupOp F X X)
  rw [zero_smul, zero_smul] at this
  exact this

lemma ptraceTo_add {X : Type} [Fintype X] [DecidableEq X] (e : O ↪ X) (P R : Op F X) :
    ptraceTo e (P + R) = ptraceTo e P + ptraceTo e R := by
  classical
  ext a a'
  simp only [ptraceTo, Matrix.of_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun y' _ => ?_))
  split_ifs <;> simp

lemma ptraceTo_smul {X : Type} [Fintype X] [DecidableEq X] (e : O ↪ X) (c : ℂ) (P : Op F X) :
    ptraceTo e (c • P) = c • ptraceTo e P := by
  classical
  ext a a'
  simp only [ptraceTo, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun y' _ => ?_))
  split_ifs <;> simp

variable {M' : Type}

noncomputable def stepF (Q' : Circuit F N' I O M' T) (ζ : M' → ℂ) (Fa : Fin T → SupOp F N' N')
    (t : Fin T) (X : Op F (N' ⊕ L)) : Op F (N' ⊕ L) :=
  tensorId (Fa t) L (tensorId (Q'.step t ζ) L X)

noncomputable def foldR (Q' : Circuit F N' I O M' T) (ζ : M' → ℂ) (Fa : Fin T → SupOp F N' N')
    (l : List (Fin T)) (X : Op F (N' ⊕ L)) : Op F (N' ⊕ L) :=
  l.foldl (fun Z t => stepF Q' ζ Fa t Z) X

lemma foldR_add (Q' : Circuit F N' I O M' T) (ζ : M' → ℂ) (Fa : Fin T → SupOp F N' N')
    (l : List (Fin T)) (X Y : Op F (N' ⊕ L)) :
    foldR Q' ζ Fa l (X + Y) = foldR Q' ζ Fa l X + foldR Q' ζ Fa l Y := by
  induction l generalizing X Y with
  | nil => rfl
  | cons t l ih =>
    simp only [foldR, List.foldl_cons] at ih ⊢
    rw [show stepF Q' ζ Fa t (X + Y) = stepF Q' ζ Fa t X + stepF Q' ζ Fa t Y by
      simp only [stepF, map_add], ih]

lemma foldR_smul (Q' : Circuit F N' I O M' T) (ζ : M' → ℂ) (Fa : Fin T → SupOp F N' N')
    (l : List (Fin T)) (c : ℂ) (X : Op F (N' ⊕ L)) :
    foldR Q' ζ Fa l (c • X) = c • foldR Q' ζ Fa l X := by
  induction l generalizing X with
  | nil => rfl
  | cons t l ih =>
    simp only [foldR, List.foldl_cons] at ih ⊢
    rw [show stepF Q' ζ Fa t (c • X) = c • stepF Q' ζ Fa t X by
      simp only [stepF, map_smul], ih]

lemma foldR_update_not_mem (Q' : Circuit F N' I O M' T) (ζ : M' → ℂ) (Fa : Fin T → SupOp F N' N')
    (k : Fin T) (Z : SupOp F N' N') (l : List (Fin T)) (hk : k ∉ l) (X : Op F (N' ⊕ L)) :
    foldR Q' ζ (Function.update Fa k Z) l X = foldR Q' ζ Fa l X := by
  induction l generalizing X with
  | nil => rfl
  | cons t l ih =>
    rw [List.mem_cons, not_or] at hk
    simp only [foldR, List.foldl_cons] at ih ⊢
    rw [show stepF Q' ζ (Function.update Fa k Z) t X = stepF Q' ζ Fa t X by
      simp only [stepF, Function.update_of_ne (Ne.symm hk.1)], ih hk.2]

lemma foldR_update_lin (Q' : Circuit F N' I O M' T) (ζ : M' → ℂ) (Fa : Fin T → SupOp F N' N')
    (k : Fin T) (l : List (Fin T)) (hl : l.Nodup) (hk : k ∈ l) (X : Op F (N' ⊕ L))
    (c : ℂ) (Z1 Z2 : SupOp F N' N') :
    foldR Q' ζ (Function.update Fa k (c • Z1 + Z2)) l X =
      c • foldR Q' ζ (Function.update Fa k Z1) l X + foldR Q' ζ (Function.update Fa k Z2) l X := by
  induction l generalizing X with
  | nil => exact absurd hk (List.not_mem_nil)
  | cons t l ih =>
    rw [List.nodup_cons] at hl
    simp only [foldR, List.foldl_cons] at ih ⊢
    by_cases htk : t = k
    · subst htk
      have e : ∀ Z, l.foldl (fun Z' t' => stepF Q' ζ (Function.update Fa t Z) t' Z')
          (stepF Q' ζ (Function.update Fa t Z) t X) =
          foldR Q' ζ Fa l (tensorId Z L (tensorId (Q'.step t ζ) L X)) := by
        intro Z
        have := foldR_update_not_mem Q' ζ Fa t Z l hl.1
          (stepF Q' ζ (Function.update Fa t Z) t X)
        simp only [foldR] at this ⊢
        rw [this]
        simp only [stepF, Function.update_self]
      rw [e, e, e, tensorId_add', tensorId_smul', LinearMap.add_apply, LinearMap.smul_apply,
        foldR_add, foldR_smul]
    · have hk' : k ∈ l := by
        rcases List.mem_cons.mp hk with h | h
        · exact absurd h.symm htk
        · exact h
      have e : ∀ Z, stepF Q' ζ (Function.update Fa k Z) t X = stepF Q' ζ Fa t X := by
        intro Z
        simp only [stepF, Function.update_of_ne htk]
      rw [e, e, e]
      exact ih hl.2 hk' _

lemma run_eq (Q' : Circuit F N' I O M' T) (Fa : Fin T → SupOp F N' N') (ζ : M' → ℂ)
    (σ : Op F (I ⊕ L)) :
    Q'.corruptedRun Fa ζ L σ = ptraceTo (Q'.outE.sumMap (Function.Embedding.refl L))
      (foldR Q' ζ Fa (List.finRange T) (embedZero (Q'.inE.sumMap (Function.Embedding.refl L)) σ)) :=
  rfl

lemma run_span (Q' : Circuit F N' I O M' T) (ζ : M' → ℂ) (σ : Op F (I ⊕ L))
    (B : Fin T → Set (SupOp F N' N')) (W : Submodule ℂ (Op F (O ⊕ L)))
    (hB : ∀ G : Fin T → SupOp F N' N', (∀ t, G t ∈ B t) → Q'.corruptedRun G ζ L σ ∈ W)
    (Fa : Fin T → SupOp F N' N') (hFa : ∀ t, Fa t ∈ Submodule.span ℂ (B t)) :
    Q'.corruptedRun Fa ζ L σ ∈ W := by
  classical
  -- linearity of the run in one fault position
  have hlin : ∀ (G : Fin T → SupOp F N' N') (k : Fin T) (c : ℂ) (Z1 Z2 : SupOp F N' N'),
      Q'.corruptedRun (Function.update G k (c • Z1 + Z2)) ζ L σ =
        c • Q'.corruptedRun (Function.update G k Z1) ζ L σ +
          Q'.corruptedRun (Function.update G k Z2) ζ L σ := by
    intro G k c Z1 Z2
    rw [run_eq, run_eq, run_eq, foldR_update_lin Q' ζ G k _ (List.nodup_finRange T)
      (List.mem_finRange k), ptraceTo_add, ptraceTo_smul]
  have hzero : ∀ (G : Fin T → SupOp F N' N') (k : Fin T),
      Q'.corruptedRun (Function.update G k 0) ζ L σ = 0 := by
    intro G k
    have h1 := hlin G k 1 0 0
    rw [smul_zero, add_zero, one_smul] at h1
    have h2 : Q'.corruptedRun (Function.update G k 0) ζ L σ +
        Q'.corruptedRun (Function.update G k 0) ζ L σ =
        Q'.corruptedRun (Function.update G k 0) ζ L σ + 0 := by
      rw [add_zero]
      exact h1.symm
    exact add_left_cancel h2
  have key : ∀ k : ℕ, ∀ G : Fin T → SupOp F N' N', (∀ t, G t ∈ Submodule.span ℂ (B t)) →
      (∀ t : Fin T, k ≤ t.val → G t ∈ B t) → Q'.corruptedRun G ζ L σ ∈ W := by
    intro k
    induction k with
    | zero => intro G _ hG; exact hB G (fun t => hG t (Nat.zero_le _))
    | succ k ih =>
      intro G hspan hG
      by_cases hk : k < T
      · set t0 : Fin T := ⟨k, hk⟩ with ht0
        have hG0 : G = Function.update G t0 (G t0) := (Function.update_eq_self t0 G).symm
        rw [hG0]
        suffices hsuf : ∀ Z ∈ Submodule.span ℂ (B t0),
            Q'.corruptedRun (Function.update G t0 Z) ζ L σ ∈ W from hsuf _ (hspan t0)
        intro Z hZspan
        induction hZspan using Submodule.span_induction with
        | mem Z hZ =>
          apply ih
          · intro t
            by_cases ht : t = t0
            · subst ht
              rw [Function.update_self]
              exact Submodule.subset_span hZ
            · rw [Function.update_of_ne ht]
              exact hspan t
          · intro t hkt
            by_cases ht : t = t0
            · subst ht
              rw [Function.update_self]
              exact hZ
            · rw [Function.update_of_ne ht]
              apply hG
              have : t.val ≠ k := fun h => ht (Fin.ext h)
              omega
        | zero =>
          rw [hzero]
          exact W.zero_mem
        | add Z1 Z2 _ _ h1 h2 =>
          have := hlin G t0 1 Z1 Z2
          rw [one_smul, one_smul] at this
          rw [this]
          exact W.add_mem h1 h2
        | smul c Z _ h =>
          have := hlin G t0 c Z 0
          rw [add_zero, hzero, add_zero] at this
          rw [this]
          exact W.smul_mem c h
      · apply ih G hspan
        intro t hkt
        exact absurd t.isLt (by omega)
  exact key T Fa hFa (fun t ht => absurd t.isLt (by omega))

end Multi

end G330


open G330 L317 in
theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {N I O M : Type} {T : ℕ} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O]
    {Kin K'in Kout K'out : Type} [Fintype Kin] [DecidableEq Kin] [Fintype K'in]
    [DecidableEq K'in] [Fintype Kout] [DecidableEq Kout] [Fintype K'out] [DecidableEq K'out]
    (Q : Circuit F N I O M T) (Erun : Set (Finset (N × Fin T)))
    (Din : DecoratedCode F I Kin K'in) (Dout : DecoratedCode F O Kout K'out)
    (Ob : Set (SupOp F Kin Kout)) (hG : IsFTGadget Q Erun Din Dout Ob) :
    (∀ (ℓ : ℕ) (ρ : Op F (Kin ⊕ Fin ℓ)) (σ : Op F (I ⊕ Fin ℓ)),
      IsDev (extBad Din.E (Fin ℓ)) (Din.encSet (Fin ℓ) {ρ}) σ →
      ∀ (A : Type) [Fintype A] [DecidableEq A] (Fa : Fin T → SupOp F (N ⊕ A) (N ⊕ A)),
        IsAvoiding Erun (extFaultSupp Fa) → ∀ ζ : M → ℂ,
          IsDev (extBad Dout.E (Fin ℓ)) (Dout.encSet (Fin ℓ) (logicalImage Ob (Fin ℓ) ρ))
            ((Q.withAncilla A).corruptedRun Fa ζ (Fin ℓ) σ)) ∧
    (IsMending Q Erun Din Dout Ob →
      ∀ (ℓ : ℕ) (ρ : Op F (Kin ⊕ Fin ℓ)) (σ : Op F (I ⊕ Fin ℓ)),
        IsDev (extBad (∅ : Set (Finset I)) (Fin ℓ)) (Din.encSet (Fin ℓ) {ρ}) σ →
        ∀ (A : Type) [Fintype A] [DecidableEq A] (Fa : Fin T → SupOp F (N ⊕ A) (N ⊕ A)),
          IsAvoiding Erun (extFaultSupp Fa) → ∀ ζ : M → ℂ,
            ∃ (r : ℕ) (σs : Fin r → Op F (O ⊕ Fin ℓ)) (Ls : Fin r → SupOp F Kin Kin),
              (Q.withAncilla A).corruptedRun Fa ζ (Fin ℓ) σ = ∑ j, σs j ∧
              ∀ j, IsDev (extBad Dout.E (Fin ℓ))
                (Dout.encSet (Fin ℓ) (logicalImage (compRight Ob (Ls j)) (Fin ℓ) ρ)) (σs j)) := by
  classical
  -- a Pauli part of an extended block fault is an avoiding fault
  have havoid : ∀ (A : Type) [Fintype A] [DecidableEq A] (Fa : Fin T → SupOp F (N ⊕ A) (N ⊕ A)),
      IsAvoiding Erun (extFaultSupp Fa) →
      ∀ P : Fin T → ((N → F) × (N → F)) × ((N → F) × (N → F)),
      (∀ t, σSup (P t) ⊆ Finset.univ.filter fun v : N => (Sum.inl v : N ⊕ A) ∈ supSupp (Fa t)) →
      IsAvoidingFault Erun (fun t => pauliSup (P t).1.1 (P t).1.2 (P t).2.1 (P t).2.2) := by
    intro A _ _ Fa hFa P hP
    refine ⟨fun _ => 1, fun _ _ => 1, fun t _ => pauliSup (P t).1.1 (P t).1.2 (P t).2.1 (P t).2.2,
      fun t _ => ⟨_, _, _, _, rfl⟩, fun t => by simp, fun idx => ?_⟩
    intro e he hsub
    apply hFa e he
    intro p hp
    have h1 := hsub hp
    simp only [faultSupp, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    rw [supSupp_pauliSup ((((P p.2).1.1, (P p.2).1.2), ((P p.2).2.1, (P p.2).2.2)))] at h1
    have h2 := hP p.2 h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
    simp only [extFaultSupp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h2
  refine ⟨?_, ?_⟩
  · intro ℓ ρ σ hσ A _ _ Fa hFa ζ
    apply run_span (Q.withAncilla A) ζ σ
      (fun t => blocks (A := A) (Finset.univ.filter fun v : N => (Sum.inl v : N ⊕ A) ∈ supSupp (Fa t)))
      _ _ Fa (fun t => mem_span_blocks (Fa t))
    intro G hGb
    choose P R hPS hGeq using hGb
    have hGe : G = fun t => supSum (pauliSup (P t).1.1 (P t).1.2 (P t).2.1 (P t).2.2)
        (pauliSup (R t).1.1 (R t).1.2 (R t).2.1 (R t).2.2) := funext hGeq
    rw [hGe]
    obtain ⟨c, hc⟩ := run_prod Q (fun t => pauliSup (P t).1.1 (P t).1.2 (P t).2.1 (P t).2.2)
      (fun t => pauliSup (R t).1.1 (R t).1.2 (R t).2.1 (R t).2.2) ζ σ
    rw [hc]
    apply Submodule.smul_mem
    exact hG.2.2.2 ℓ ρ σ hσ _ (havoid A Fa hFa P hPS) ζ
  · intro hM ℓ ρ σ hσ A _ _ Fa hFa ζ
    let Mend : Submodule ℂ (Op F (O ⊕ Fin ℓ)) :=
      { carrier := {X | ∃ (r : ℕ) (σs : Fin r → Op F (O ⊕ Fin ℓ)) (Ls : Fin r → SupOp F Kin Kin),
          X = ∑ j, σs j ∧ ∀ j, IsDev (extBad Dout.E (Fin ℓ))
            (Dout.encSet (Fin ℓ) (logicalImage (compRight Ob (Ls j)) (Fin ℓ) ρ)) (σs j)}
        add_mem' := by
          rintro X Y ⟨r1, σs1, Ls1, h1, hd1⟩ ⟨r2, σs2, Ls2, h2, hd2⟩
          refine ⟨r1 + r2, Fin.append σs1 σs2, Fin.append Ls1 Ls2, ?_, fun j => ?_⟩
          · rw [Fin.sum_univ_add, h1, h2]
            simp [Fin.append_left, Fin.append_right]
          · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
            · rw [Fin.append_left, Fin.append_left]
              exact hd1 i
            · rw [Fin.append_right, Fin.append_right]
              exact hd2 i
        zero_mem' := ⟨0, Fin.elim0, Fin.elim0, by simp, fun j => j.elim0⟩
        smul_mem' := by
          rintro c X ⟨r, σs, Ls, h, hd⟩
          exact ⟨r, fun j => c • σs j, Ls, by rw [h, Finset.smul_sum],
            fun j => Submodule.smul_mem _ c (hd j)⟩ }
    have hmem : (Q.withAncilla A).corruptedRun Fa ζ (Fin ℓ) σ ∈ Mend := by
      apply run_span (Q.withAncilla A) ζ σ
        (fun t => blocks (A := A) (Finset.univ.filter fun v : N => (Sum.inl v : N ⊕ A) ∈ supSupp (Fa t)))
        _ _ Fa (fun t => mem_span_blocks (Fa t))
      intro G hGb
      choose P R hPS hGeq using hGb
      have hGe : G = fun t => supSum (pauliSup (P t).1.1 (P t).1.2 (P t).2.1 (P t).2.2)
          (pauliSup (R t).1.1 (R t).1.2 (R t).2.1 (R t).2.2) := funext hGeq
      rw [hGe]
      obtain ⟨c, hc⟩ := run_prod Q (fun t => pauliSup (P t).1.1 (P t).1.2 (P t).2.1 (P t).2.2)
        (fun t => pauliSup (R t).1.1 (R t).1.2 (R t).2.1 (R t).2.2) ζ σ
      rw [hc]
      apply Submodule.smul_mem
      exact hM.2 ℓ ρ σ hσ _ (havoid A Fa hFa P hPS) ζ
    exact hmem
