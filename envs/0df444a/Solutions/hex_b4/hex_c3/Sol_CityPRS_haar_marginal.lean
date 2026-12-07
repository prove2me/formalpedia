-- Prove2me | solution 1 for CityPRS.haar_marginal
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:31:40.868347+00:00
-- url     : https://prove2.me/submissions/6c00710e-5650-4993-bf02-6ddca3ff9ec2

import Mathlib
import Definitions.hex_4a.hex_14.Def_CityPRS

open scoped BigOperators Matrix ComplexOrder

namespace CityPRS

lemma permOp_mul' (t d : ℕ) (σ τ : Equiv.Perm (Fin t)) :
    permOp t d σ * permOp t d τ = permOp t d (τ * σ) := by
  ext x z
  simp only [permOp, Matrix.mul_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (z ∘ τ)]
  · rw [if_pos rfl]; rfl
  · intro b _ hb; simp [hb]
  · simp

lemma permOp_conjTranspose' (t d : ℕ) (σ : Equiv.Perm (Fin t)) :
    (permOp t d σ)ᴴ = permOp t d σ⁻¹ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, permOp]
  have : (y = x ∘ σ) ↔ (x = y ∘ ⇑σ⁻¹) := by
    constructor
    · rintro rfl; funext i; simp
    · rintro rfl; funext i; simp
  by_cases h : y = x ∘ σ
  · rw [if_pos h, if_pos (this.mp h)]; simp
  · rw [if_neg h, if_neg ((not_congr this).mp h)]; simp

lemma symProj_conjTranspose' (t d : ℕ) : (symProj t d)ᴴ = symProj t d := by
  unfold symProj
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [permOp_conjTranspose']
  congr 1
  · simp
  · exact Fintype.sum_equiv (Equiv.inv _) _ _ (fun _ => rfl)

lemma symProj_mul_self' (t d : ℕ) : symProj t d * symProj t d = symProj t d := by
  unfold symProj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul]
  simp only [Finset.mul_sum, permOp_mul']
  have h : ∀ σ : Equiv.Perm (Fin t), ∑ τ : Equiv.Perm (Fin t), permOp t d (τ * σ)
      = ∑ ρ : Equiv.Perm (Fin t), permOp t d ρ := fun σ =>
    Fintype.sum_equiv (Equiv.mulRight σ) _ _ (fun _ => rfl)
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  have : (t.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos t).ne'
  field_simp

/-- multiset of values -/
def msetOf {t d : ℕ} (x : Fin t → Fin d) : Sym (Fin d) t :=
  ⟨Finset.univ.val.map x, by simp⟩

lemma msetOf_comp {t d : ℕ} (x : Fin t → Fin d) (e : Equiv.Perm (Fin t)) :
    msetOf (x ∘ e) = msetOf x := by
  apply Subtype.ext
  simp only [msetOf]
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

lemma msetOf_eq_iff {t d : ℕ} (x y : Fin t → Fin d) :
    msetOf x = msetOf y → ∃ e : Equiv.Perm (Fin t), x = y ∘ e := by
  intro h
  have hc : ∀ c, Fintype.card {a // x a = c} = Fintype.card {a // y a = c} := by
    intro c
    have := congrArg (fun s : Sym (Fin d) t => Multiset.count c s.val) h
    simp only [msetOf, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [Finset.card, Finset.filter_val]
    convert this using 3 <;> simp [eq_comm]
  refine ⟨Equiv.ofFiberEquiv (fun c => Fintype.equivOfCardEq (hc c)), ?_⟩
  funext a
  exact (Equiv.ofFiberEquiv_map _ a).symm

lemma msetOf_surj {t d : ℕ} : Function.Surjective (msetOf (t := t) (d := d)) := by
  rintro ⟨s, hs⟩
  induction s using Quotient.inductionOn with
  | h l =>
    have hl : l.length = t := by simpa using hs
    refine ⟨fun i => l.get (Fin.cast hl.symm i), ?_⟩
    apply Subtype.ext
    simp only [msetOf, Fin.univ_val_map]
    have : (List.ofFn fun i => l.get (Fin.cast hl.symm i)) = l := by
      subst hl; simp
    rw [this]; rfl

lemma card_orbits (t d : ℕ) :
    letI := (arrowAction : MulAction (Equiv.Perm (Fin t)) (Fin t → Fin d))
    Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin t)) (Fin t → Fin d)) =
      (d + t - 1).choose t := by
  let _ := (arrowAction : MulAction (Equiv.Perm (Fin t)) (Fin t → Fin d))
  have : Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin t)) (Fin t → Fin d)) =
      Nat.card (Sym (Fin d) t) := by
    apply Nat.card_congr
    refine Equiv.ofBijective (Quotient.lift msetOf ?_) ⟨?_, ?_⟩
    · rintro a b ⟨g, rfl⟩
      exact msetOf_comp b _
    · intro p q
      induction p using Quotient.inductionOn with | h x => ?_
      induction q using Quotient.inductionOn with | h y => ?_
      intro hxy
      obtain ⟨e, he⟩ := msetOf_eq_iff x y hxy
      apply Quotient.sound
      refine ⟨e⁻¹, ?_⟩
      rw [he]; rfl
    · intro s
      obtain ⟨x, rfl⟩ := msetOf_surj s
      exact ⟨Quotient.mk _ x, rfl⟩
  rw [this, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin]


lemma sum_fix (t d : ℕ) : ∑ σ : Equiv.Perm (Fin t),
    (Finset.univ.filter (fun x : Fin t → Fin d => x = x ∘ σ)).card =
      (d + t - 1).choose t * t.factorial := by
  classical
  let _ := (arrowAction : MulAction (Equiv.Perm (Fin t)) (Fin t → Fin d))
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (Fin t)) (Fin t → Fin d)
  rw [← Nat.card_eq_fintype_card (α := MulAction.orbitRel.Quotient _ _), card_orbits,
    Fintype.card_perm, Fintype.card_fin] at hB
  rw [← hB]
  apply Fintype.sum_congr; intro σ
  rw [← Fintype.card_subtype]
  apply Fintype.card_congr
  refine Equiv.subtypeEquivRight ?_
  intro x
  rw [MulAction.mem_fixedBy]
  change x = x ∘ σ ↔ x ∘ ⇑σ⁻¹ = x
  constructor
  · intro h; funext i
    have := congrFun h (σ⁻¹ i); simp at this; simpa using this
  · intro h; funext i
    have := congrFun h (σ i); simpa using this

lemma trace_permOp (t d : ℕ) (σ : Equiv.Perm (Fin t)) :
    (permOp t d σ).trace = ((Finset.univ.filter (fun x : Fin t → Fin d => x = x ∘ σ)).card : ℂ) := by
  simp [Matrix.trace, permOp]

lemma trace_symProj (t d : ℕ) : (symProj t d).trace = ((d + t - 1).choose t : ℂ) := by
  unfold symProj
  rw [Matrix.trace_smul, Matrix.trace_sum]
  simp only [trace_permOp]
  rw [← Nat.cast_sum, sum_fix, smul_eq_mul, Nat.cast_mul]
  have : (t.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos t).ne'
  field_simp

lemma symProj_posSemidef (t d : ℕ) : (symProj t d).PosSemidef := by
  have h : symProj t d = (symProj t d)ᴴ * symProj t d := by
    rw [symProj_conjTranspose', symProj_mul_self']
  rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self _

lemma choose_ne_zero' (t d : ℕ) (hd : 0 < d) : (((d + t - 1).choose t : ℕ) : ℂ) ≠ 0 := by
  have : 0 < (d + t - 1).choose t := Nat.choose_pos (by omega)
  exact_mod_cast this.ne'

lemma haar_psd (t d : ℕ) : (haar t d).PosSemidef := by
  unfold haar
  apply (symProj_posSemidef t d).smul
  apply inv_nonneg.mpr
  exact_mod_cast Nat.zero_le _

lemma haar_trace (t d : ℕ) (hd : 0 < d) : (haar t d).trace = 1 := by
  unfold haar
  rw [Matrix.trace_smul, trace_symProj, smul_eq_mul]
  exact inv_mul_cancel₀ (choose_ne_zero' t d hd)

lemma init_eq_imp_fix {t d : ℕ} (σ : Equiv.Perm (Fin (t + 1))) (x : Fin (t + 1) → Fin d)
    (h : Fin.init x = Fin.init (x ∘ σ)) : x = x ∘ σ := by
  have hs : ∑ i, ((x (σ i) : ℕ)) = ∑ i, (x i : ℕ) :=
    Equiv.sum_comp σ (fun i => (x i : ℕ))
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := fun i => (x i : ℕ))] at hs
  have hi : ∀ i : Fin t, x (Fin.castSucc i) = x (σ (Fin.castSucc i)) := fun i => congrFun h i
  have hsum : ∑ i : Fin t, ((x (σ (Fin.castSucc i)) : ℕ)) = ∑ i : Fin t, (x (Fin.castSucc i) : ℕ) :=
    Finset.sum_congr rfl (fun i _ => by rw [hi i])
  rw [hsum] at hs
  have hl : x (σ (Fin.last t)) = x (Fin.last t) := Fin.ext (by omega)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact hl.symm
  · exact hi j

lemma trace_onLast_permOp {t d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) (σ : Equiv.Perm (Fin (t + 1))) :
    (onLast (t := t) P * permOp (t + 1) d σ).trace =
      ∑ x : Fin (t + 1) → Fin d, if x = x ∘ σ then P (x (Fin.last t)) (x (Fin.last t)) else 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, onLast, permOp, mul_ite, mul_one,
    mul_zero]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (x ∘ σ)]
  · rw [if_pos rfl]
    by_cases h : x = x ∘ σ
    · rw [if_pos h, ← h, if_pos rfl, one_mul]
    · rw [if_neg h]
      have : ¬ Fin.init x = Fin.init (x ∘ σ) := fun h' => h (init_eq_imp_fix σ x h')
      rw [if_neg this, zero_mul]
  · intro b _ hb; rw [if_neg hb]
  · simp

/-- swap relabelling -/
def relab {t d : ℕ} (a b : Fin d) : (Fin t → Fin d) ≃ (Fin t → Fin d) where
  toFun x := Equiv.swap a b ∘ x
  invFun x := Equiv.swap a b ∘ x
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

lemma count_const {t d : ℕ} (σ : Equiv.Perm (Fin (t + 1))) (a b : Fin d) :
    (∑ x : Fin (t + 1) → Fin d, if x = x ∘ σ ∧ x (Fin.last t) = a then (1 : ℂ) else 0) =
    ∑ x : Fin (t + 1) → Fin d, if x = x ∘ σ ∧ x (Fin.last t) = b then (1 : ℂ) else 0 := by
  apply Fintype.sum_equiv (relab a b)
  intro x
  have h1 : (relab a b x = relab a b x ∘ σ) ↔ x = x ∘ σ := by
    simp only [relab, Equiv.coe_fn_mk]
    constructor
    · intro h; funext i; have := congrFun h i; simpa using this
    · intro h; funext i; exact congrArg (Equiv.swap a b) (congrFun h i)
  have h2 : (relab a b x (Fin.last t) = b) ↔ x (Fin.last t) = a := by
    simp only [relab, Equiv.coe_fn_mk, Function.comp_apply]
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  simp only [h1, h2]

lemma trace_onLast_permOp' {t d : ℕ} (hd : 0 < d) (P : Matrix (Fin d) (Fin d) ℂ)
    (σ : Equiv.Perm (Fin (t + 1))) :
    (onLast (t := t) P * permOp (t + 1) d σ).trace * d = P.trace * (permOp (t + 1) d σ).trace := by
  set a0 : Fin d := ⟨0, hd⟩
  set N := ∑ x : Fin (t + 1) → Fin d, if x = x ∘ σ ∧ x (Fin.last t) = a0 then (1 : ℂ) else 0
  have hN : ∀ a, (∑ x : Fin (t + 1) → Fin d, if x = x ∘ σ ∧ x (Fin.last t) = a then (1 : ℂ) else 0)
      = N := fun a => count_const σ a a0
  have e1 : (onLast (t := t) P * permOp (t + 1) d σ).trace = P.trace * N := by
    rw [trace_onLast_permOp, Matrix.trace, Finset.sum_mul]
    have : ∀ a : Fin d, Matrix.diag P a * N = ∑ x : Fin (t + 1) → Fin d,
        Matrix.diag P a * (if x = x ∘ σ ∧ x (Fin.last t) = a then (1 : ℂ) else 0) := by
      intro a; rw [← hN a, Finset.mul_sum]
    simp_rw [this]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    by_cases h : x = x ∘ σ
    · rw [if_pos h]
      have hh : ∀ a, (x = x ∘ σ ∧ x (Fin.last t) = a) ↔ x (Fin.last t) = a := fun a => and_iff_right h
      simp only [hh, mul_ite, mul_one, mul_zero, Matrix.diag]
      rw [Finset.sum_ite_eq]; simp
    · simp only [h, false_and, if_false, mul_zero, Finset.sum_const_zero]
  have e2 : (permOp (t + 1) d σ).trace = d * N := by
    simp only [Matrix.trace, Matrix.diag, permOp]
    have : ∀ x : Fin (t + 1) → Fin d, (if x = x ∘ σ then (1 : ℂ) else 0) =
        ∑ a : Fin d, if x = x ∘ σ ∧ x (Fin.last t) = a then (1 : ℂ) else 0 := by
      intro x
      by_cases h : x = x ∘ σ
      · rw [if_pos h]
        have hh : ∀ a, (x = x ∘ σ ∧ x (Fin.last t) = a) ↔ x (Fin.last t) = a :=
          fun a => and_iff_right h
        simp only [hh]
        rw [Finset.sum_ite_eq]; simp
      · simp only [h, false_and, if_false, Finset.sum_const_zero]
    simp_rw [this]
    rw [Finset.sum_comm]
    simp_rw [hN]
    simp
  rw [e1, e2]; ring

lemma trace_onLast_haar_mul {t d : ℕ} (hd : 0 < d) (P : Matrix (Fin d) (Fin d) ℂ) :
    (onLast (t := t) P * haar (t + 1) d).trace * d = P.trace * (haar (t + 1) d).trace := by
  unfold haar symProj
  simp only [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  rw [mul_assoc, mul_assoc, Finset.sum_mul]
  simp_rw [trace_onLast_permOp' hd]
  rw [← Finset.mul_sum]
  ring

lemma haar_marginal' (t d : ℕ) (hd : 0 < d) (P : Matrix (Fin d) (Fin d) ℂ) :
    (onLast (t := t) P * haar (t + 1) d).trace = P.trace / d := by
  have h := trace_onLast_haar_mul (t := t) hd P
  rw [haar_trace (t + 1) d hd, mul_one] at h
  have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [← h]; field_simp

end CityPRS

open CityPRS in
theorem solution (t d : ℕ) (hd : 0 < d) (P : Matrix (Fin d) (Fin d) ℂ) :
    (onLast (t := t) P * haar (t + 1) d).trace = P.trace / d :=
  haar_marginal' t d hd P

#print axioms solution
