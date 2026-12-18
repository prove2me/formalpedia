-- Prove2me | solution 1 for QMA2QuantumSep.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:58:03.305489+00:00
-- url     : https://prove2.me/submissions/a6bbf002-694d-4062-a1e6-2674f4c006a3

import Mathlib
import Definitions.hex_f4.hex_e7.Def_QMA2QuantumSep_Projectors

set_option autoImplicit false

open QMA2QuantumSep

namespace J42

open Equiv

variable {X : Type} [Fintype X] [DecidableEq X]

/-- number of cycles (including fixed points) -/
noncomputable def ncyc (ω : Perm X) : ℕ := Nat.card (Quotient (Perm.SameCycle.setoid ω))

omit [Fintype X] [DecidableEq X] in
lemma const_pow {β : Type} (ω : Perm X) (z : X → β) (h : ∀ x, z (ω x) = z x) :
    ∀ (n : ℕ) (x : X), z ((ω ^ n) x) = z x := by
  intro n
  induction n with
  | zero => intro x; simp
  | succ n ih => intro x; rw [pow_succ', Perm.mul_apply, h, ih]

omit [Fintype X] [DecidableEq X] in
lemma const_zpow {β : Type} (ω : Perm X) (z : X → β) (h : ∀ x, z (ω x) = z x) (i : ℤ) (x : X) :
    z ((ω ^ i) x) = z x := by
  have h' : ∀ x, z (ω⁻¹ x) = z x := fun x => by
    have := h (ω⁻¹ x)
    rw [show ω (ω⁻¹ x) = x from by simp] at this
    exact this.symm
  cases i with
  | ofNat n => simp only [Int.ofNat_eq_natCast, zpow_natCast]; exact const_pow ω z h n x
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact const_pow ω⁻¹ z h' (n + 1) x

omit [Fintype X] [DecidableEq X] in
lemma card_fixed_fun [Finite X] (ω : Perm X) (d : ℕ) :
    Nat.card {z : X → Fin d // ∀ x, z (ω x) = z x} = d ^ ncyc ω := by
  let e : {z : X → Fin d // ∀ x, z (ω x) = z x} ≃ (Quotient (Perm.SameCycle.setoid ω) → Fin d) :=
    { toFun := fun z => Quotient.lift z.1 (fun a b hab => by
        obtain ⟨i, hi⟩ := hab
        rw [← hi, const_zpow ω z.1 z.2 i a])
      invFun := fun f => ⟨fun x => f ⟦x⟧, fun x => by
        have hs : ω.SameCycle (ω x) x := (Perm.sameCycle_apply_left).2 (Perm.SameCycle.refl ω x)
        exact congrArg f (Quotient.sound hs)⟩
      left_inv := fun z => by ext x; rfl
      right_inv := fun f => by
        funext q
        induction q using Quotient.inductionOn
        rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin d), Fintype.card_fin]
  rfl


/-- classify points: fixed points, or the cycle through them -/
def gcl (ω : Perm X) (x : X) : Perm X ⊕ X :=
  if ω x = x then Sum.inr x else Sum.inl (ω.cycleOf x)

lemma gcl_of_same (ω : Perm X) {x y : X} (h : ω.SameCycle x y) : gcl ω x = gcl ω y := by
  unfold gcl
  by_cases hx : ω x = x
  · have hy : ω y = y := (h.apply_eq_self_iff).1 hx
    have hxy : x = y := by
      obtain ⟨i, hi⟩ := h
      rw [← hi]
      exact (Perm.zpow_apply_eq_self_of_apply_eq_self hx i).symm
    rw [if_pos hx, if_pos hy, hxy]
  · have hy : ¬ ω y = y := fun hy => hx ((h.apply_eq_self_iff).2 hy)
    rw [if_neg hx, if_neg hy, h.cycleOf_eq]

lemma same_of_gcl (ω : Perm X) {x y : X} (h : gcl ω x = gcl ω y) : ω.SameCycle x y := by
  unfold gcl at h
  by_cases hx : ω x = x <;> by_cases hy : ω y = y
  · rw [if_pos hx, if_pos hy] at h
    cases h; exact Perm.SameCycle.refl ω x
  · rw [if_pos hx, if_neg hy] at h; cases h
  · rw [if_neg hx, if_pos hy] at h; cases h
  · rw [if_neg hx, if_neg hy] at h
    have hc : ω.cycleOf x = ω.cycleOf y := Sum.inl.inj h
    have hy' : y ∈ (ω.cycleOf y).support :=
      (Perm.mem_support_cycleOf_iff).2 ⟨Perm.SameCycle.refl ω y, Perm.mem_support.2 hy⟩
    rw [← hc] at hy'
    exact ((Perm.mem_support_cycleOf_iff).1 hy').1


lemma ncyc_eq_image (ω : Perm X) : ncyc ω = (Finset.univ.image (gcl ω)).card := by
  let f : Quotient (Perm.SameCycle.setoid ω) → ↥(Finset.univ.image (gcl ω)) := fun q =>
    ⟨Quotient.lift (gcl ω) (fun a b h => gcl_of_same ω h) q, by
      induction q using Quotient.inductionOn with
      | h x => simp⟩
  have hf : Function.Bijective f := by
    constructor
    · intro q1 q2 h
      induction q1 using Quotient.inductionOn with
      | h x =>
      induction q2 using Quotient.inductionOn with
      | h y =>
      apply Quotient.sound
      have h' : gcl ω x = gcl ω y := congrArg Subtype.val h
      exact same_of_gcl ω h'
    · intro ⟨v, hv⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv
      obtain ⟨x, rfl⟩ := hv
      exact ⟨⟦x⟧, rfl⟩
  unfold ncyc
  rw [Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_coe]

lemma image_eq (ω : Perm X) : Finset.univ.image (gcl ω) =
    ω.cycleFactorsFinset.map Function.Embedding.inl ∪
      (Finset.univ.filter (fun x => ω x = x)).map Function.Embedding.inr := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
    Finset.mem_filter, Function.Embedding.inl_apply, Function.Embedding.inr_apply]
  constructor
  · rintro ⟨x, rfl⟩
    unfold gcl
    by_cases hx : ω x = x
    · rw [if_pos hx]; right; exact ⟨x, hx, rfl⟩
    · rw [if_neg hx]; left
      exact ⟨ω.cycleOf x, (Perm.cycleOf_mem_cycleFactorsFinset_iff).2 (Perm.mem_support.2 hx), rfl⟩
  · rintro (⟨c, hc, rfl⟩ | ⟨x, hx, rfl⟩)
    · have hcyc := (Perm.mem_cycleFactorsFinset_iff.1 hc).1
      obtain ⟨a, ha⟩ := hcyc.nonempty_support
      have hc' : c = ω.cycleOf a := Perm.cycle_is_cycleOf ha hc
      have haω : a ∈ ω.support := Perm.mem_cycleFactorsFinset_support_le hc ha
      refine ⟨a, ?_⟩
      unfold gcl
      rw [if_neg (Perm.mem_support.1 haω), hc']
    · refine ⟨x, ?_⟩
      unfold gcl
      rw [if_pos hx]

lemma ncyc_formula (ω : Perm X) :
    ncyc ω = Multiset.card ω.cycleType + (Fintype.card X - ω.support.card) := by
  rw [ncyc_eq_image, image_eq, Finset.card_union_of_disjoint]
  · rw [Finset.card_map, Finset.card_map]
    congr 1
    · rw [Perm.cycleType_def, Multiset.card_map]; rfl
    · have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun x => ω x = x)
      have hs : ω.support = Finset.univ.filter (fun x => ¬ ω x = x) := by
        ext x; simp [Perm.mem_support]
      rw [hs, Finset.card_univ] at *
      omega
  · rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at h1 h2
    obtain ⟨c, _, rfl⟩ := h1
    obtain ⟨x, _, hx⟩ := h2
    cases hx

lemma parity (ω : Perm X) :
    ((-1 : ℤ) ^ ncyc ω) = (-1) ^ (Fintype.card X) * ((Perm.sign ω : ℤˣ) : ℤ) := by
  rw [ncyc_formula, Perm.sign_of_cycleType, Perm.sum_cycleType]
  have hle : ω.support.card ≤ Fintype.card X := Finset.card_le_univ _
  set s := ω.support.card
  set c := Multiset.card ω.cycleType
  set N := Fintype.card X
  push_cast
  have e : N = (N - s) + s := by omega
  conv_rhs => rw [e]
  rw [pow_add, pow_add, pow_add]
  have h2 : ((-1 : ℤ) ^ s) * ((-1) ^ s) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  calc (-1 : ℤ) ^ c * (-1) ^ (N - s) = (-1) ^ c * (-1) ^ (N - s) * ((-1 : ℤ) ^ s * (-1) ^ s) := by
        rw [h2, mul_one]
    _ = _ := by ring


end J42

namespace J42b

open QMA2QuantumSep Equiv

variable {d t : ℕ}

abbrev Y (d : ℕ) := (Fin d × Fin d) × (Fin d × Fin d)

/-- generic weighted symmetriser entry -/
noncomputable def Pgen (d : ℕ) (w : Perm (Fin 4) → ℂ) : Matrix (Y d) (Y d) ℂ :=
  fun p p' => (1 / 24 : ℂ) * ∑ τ : Perm (Fin 4), w τ * (if split4 p ∘ τ = split4 p' then 1 else 0)

lemma piMinus_eq (d : ℕ) : piMinus d = Pgen d (fun τ => ((Perm.sign τ : ℤ) : ℂ)) := by
  ext p p'
  simp only [piMinus, antiProj, Pgen, Matrix.smul_apply, Matrix.sum_apply, permOp, smul_eq_mul]
  norm_num [Nat.factorial]

lemma piPlus_eq (d : ℕ) : piPlus d = Pgen d (fun _ => 1) := by
  ext p p'
  simp only [piPlus, symProj, Pgen, Matrix.smul_apply, Matrix.sum_apply, permOp, smul_eq_mul, one_mul]
  norm_num [Nat.factorial]

/-- the constraint set for a choice of permutations -/
def good (π σ : Perm (Fin t)) (T : Fin t → Perm (Fin 4)) (y : Fin t → Y d) : Prop :=
  ∀ i, split4 (y i) ∘ T i = split4 ((y (π.symm i)).1, (y (σ.symm i)).2)

noncomputable instance (π σ : Perm (Fin t)) (T : Fin t → Perm (Fin 4)) :
    DecidablePred (good (d := d) π σ T) := by
  unfold good; infer_instance

lemma jInv_expand (π σ : Perm (Fin t)) (w : Perm (Fin 4) → ℂ) :
    jInv π σ (Pgen d w) = ∑ T : Fin t → Perm (Fin 4),
      (1 / 24 : ℂ) ^ t * (∏ i, w (T i)) *
        ((Finset.univ.filter (good (d := d) π σ T)).card : ℂ) := by
  unfold jInv Pgen
  simp_rw [Finset.mul_sum]
  simp_rw [Finset.prod_univ_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr (by simp) 
  intro T _
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_boole, mul_assoc]
  by_cases hg : good π σ T y
  · rw [if_pos (fun i _ => hg i), if_pos hg]; simp
  · rw [if_neg (fun h => hg (fun i => h i (Finset.mem_univ _))), if_neg hg]; simp


def rho (π σ : Perm (Fin t)) (k : Fin 4) : Perm (Fin t) := if k.val < 2 then π.symm else σ.symm

def mu (T : Fin t → Perm (Fin 4)) : Perm (Fin t × Fin 4) := Equiv.prodCongrRight (fun i => T i)

def nu (π σ : Perm (Fin t)) : Perm (Fin t × Fin 4) := Equiv.prodCongrLeft (fun k => rho π σ k)

def om (π σ : Perm (Fin t)) (T : Fin t → Perm (Fin 4)) : Perm (Fin t × Fin 4) :=
  (mu T).symm.trans (nu π σ)

def E (d t : ℕ) : (Fin t → Y d) ≃ (Fin t × Fin 4 → Fin d) where
  toFun y := fun x => split4 (y x.1) x.2
  invFun z := fun i => ((z (i, 0), z (i, 1)), (z (i, 2), z (i, 3)))
  left_inv y := by funext i; simp [split4]
  right_inv z := by
    funext x
    obtain ⟨i, k⟩ := x
    fin_cases k <;> rfl

lemma split4_rho (π σ : Perm (Fin t)) (y : Fin t → Y d) (i : Fin t) (k : Fin 4) :
    split4 ((y (π.symm i)).1, (y (σ.symm i)).2) k = E d t y (rho π σ k i, k) := by
  fin_cases k <;> simp [split4, rho, E]

lemma good_iff1 (π σ : Perm (Fin t)) (T : Fin t → Perm (Fin 4)) (y : Fin t → Y d) :
    good π σ T y ↔ ∀ x, E d t y (mu T x) = E d t y (nu π σ x) := by
  constructor
  · intro h x
    obtain ⟨i, k⟩ := x
    have h1 := congrFun (h i) k
    simp only [Function.comp] at h1
    rw [split4_rho] at h1
    simpa [mu, nu, E, Equiv.prodCongrRight_apply, Equiv.prodCongrLeft_apply] using h1
  · intro h i
    funext k
    have h1 := h (i, k)
    simp only [Function.comp]
    rw [split4_rho]
    simpa [mu, nu, E, Equiv.prodCongrRight_apply, Equiv.prodCongrLeft_apply] using h1

lemma good_iff (π σ : Perm (Fin t)) (T : Fin t → Perm (Fin 4)) (y : Fin t → Y d) :
    good π σ T y ↔ ∀ u, E d t y (om π σ T u) = E d t y u := by
  rw [good_iff1]
  constructor
  · intro h u
    have := h ((mu T).symm u)
    rw [Equiv.apply_symm_apply] at this
    show E d t y (nu π σ ((mu T).symm u)) = E d t y u
    exact this.symm
  · intro h x
    have := h (mu T x)
    have e : om π σ T (mu T x) = nu π σ x := by
      simp [om, Equiv.trans_apply]
    rw [e] at this
    exact this.symm

lemma card_good (π σ : Perm (Fin t)) (T : Fin t → Perm (Fin 4)) :
    (Finset.univ.filter (good (d := d) π σ T)).card = d ^ J42.ncyc (om π σ T) := by
  rw [← J42.card_fixed_fun (om π σ T) d]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact (E d t).subtypeEquiv (fun y => good_iff π σ T y)

lemma sign_om (π σ : Perm (Fin t)) (T : Fin t → Perm (Fin 4)) :
    Perm.sign (om π σ T) = ∏ i, Perm.sign (T i) := by
  have h1 : om π σ T = nu π σ * (mu T)⁻¹ := rfl
  rw [h1, Perm.sign_mul, Perm.sign_inv, nu, mu, Perm.sign_prodCongrLeft, Perm.sign_prodCongrRight]
  rw [Fin.prod_univ_four]
  simp only [rho]
  norm_num

end J42b

open QMA2QuantumSep Equiv J42b in
theorem sol42 (t : ℕ) (ht : 1 ≤ t) (π σ : Equiv.Perm (Fin t)) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ 4 * t ∧
      (∀ d : ℕ, 4 ≤ d → ((q.eval (d : ℝ) : ℝ) : ℂ) = jInv π σ (piMinus d)) ∧
      (∀ d : ℕ, 1 ≤ d → ((q.eval (-(d : ℝ)) : ℝ) : ℂ) = jInv π σ (piPlus d)) := by
  set sg : (Fin t → Perm (Fin 4)) → ℝ := fun T => ∏ i, ((Perm.sign (T i) : ℤ) : ℝ) with hsg
  set k : (Fin t → Perm (Fin 4)) → ℕ := fun T => J42.ncyc (om π σ T) with hk
  refine ⟨∑ T : Fin t → Perm (Fin 4), Polynomial.C ((1 / 24 : ℝ) ^ t * sg T) * Polynomial.X ^ (k T),
    ?_, ?_, ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro T _
    refine le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) ?_
    have h1 : J42.ncyc (om π σ T) ≤ Nat.card (Fin t × Fin 4) :=
      Nat.card_le_card_of_surjective _ (Quotient.mk_surjective (s := Perm.SameCycle.setoid (om π σ T)))
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      Fintype.card_fin] at h1
    show J42.ncyc (om π σ T) ≤ 4 * t
    linarith
  · intro d _
    rw [piMinus_eq, jInv_expand]
    rw [Polynomial.eval_finsetSum]
    push_cast
    apply Finset.sum_congr rfl
    intro T _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [card_good]
    simp only [hsg, hk]
    push_cast
    ring
  · intro d _
    rw [piPlus_eq, jInv_expand]
    rw [Polynomial.eval_finsetSum]
    push_cast
    apply Finset.sum_congr rfl
    intro T _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [card_good]
    have hpar := J42.parity (om π σ T)
    rw [sign_om, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hpar
    have h4 : ((-1 : ℤ) ^ (t * 4)) = 1 := by
      rw [mul_comm, pow_mul]; norm_num
    rw [h4, one_mul, Units.coe_prod] at hpar
    have hparR : ((-1 : ℝ) ^ (k T)) = sg T := by
      simp only [hk, hsg]
      have := congrArg (fun z : ℤ => (z : ℝ)) hpar
      push_cast at this
      exact this
    have hsq : sg T * sg T = 1 := by
      simp only [hsg]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro i _
      rcases Int.units_eq_one_or (Perm.sign (T i)) with h | h <;> rw [h] <;> norm_num
    have e1 : (-(d : ℝ)) ^ (k T) = (-1) ^ (k T) * (d : ℝ) ^ (k T) := by
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [e1, hparR]
    have e2 : (1 / 24 : ℝ) ^ t * sg T * (sg T * (d : ℝ) ^ (k T)) = (1 / 24 : ℝ) ^ t * (d : ℝ) ^ (k T) := by
      rw [← mul_assoc, mul_assoc ((1 / 24 : ℝ) ^ t), hsq, mul_one]
    have e3 := congrArg (fun z : ℝ => (z : ℂ)) e2
    push_cast at e3 ⊢
    simp only [hk] at e3 ⊢
    rw [e3]
    simp

/-- Lemma 4.2 (arXiv:2609.02865v1, p. 12). Fix `t ≥ 1` and `π, σ ∈ S_t`. There is a polynomial
`q_{π,σ} ∈ ℝ[x]` of degree at most `4t` such that `q_{π,σ}(d) = J_{π,σ}(Π⁻_d)` for every integer
`d ≥ 4`, and `q_{π,σ}(−d) = J_{π,σ}(Π⁺_d)` for every integer `d ≥ 1`, where
`J_{π,σ}(P) = tr[P^{⊗t}(R^A_π ⊗ R^B_σ)]` with `A = B = (ℂ^d)^{⊗2}` and `Π^±_d` taken across `(12 | 34)`. -/
theorem solution (t : ℕ) (ht : 1 ≤ t) (π σ : Equiv.Perm (Fin t)) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ 4 * t ∧
      (∀ d : ℕ, 4 ≤ d → ((q.eval (d : ℝ) : ℝ) : ℂ) = jInv π σ (piMinus d)) ∧
      (∀ d : ℕ, 1 ≤ d → ((q.eval (-(d : ℝ)) : ℝ) : ℂ) = jInv π σ (piPlus d)) :=
  sol42 t ht π σ
