-- Prove2me | solution 1 for QThermalClassical.theorem_35
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:11:10.161014+00:00
-- url     : https://prove2.me/submissions/782c7e94-5cae-471d-94bd-4465112e6c1a

import Mathlib
import Definitions.hex_75.hex_04.Def_QThermalClassical_ham
import Definitions.hex_ed.hex_63.Def_QThermalClassical_gibbs
import Definitions.hex_7c.hex_eb.Def_QThermalClassical_IsSeparable
import Definitions.hex_98.hex_12.Def_QThermalClassical_IsCommutingPauli
import Definitions.hex_2d.hex_18.Def_QThermalClassical_ent35Coeff

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open QThermalClassical
open scoped Matrix ComplexOrder MatrixOrder

namespace T35

section Generic

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma tensorOp_mul (M N : Q → Matrix Bool Bool ℂ) :
    tensorOp M * tensorOp N = tensorOp (fun q => M q * N q) := by
  ext a b
  simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib]

lemma tensorOp_one : tensorOp (fun _ : Q => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext a b
  simp only [tensorOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨q, hq⟩ : ∃ q, a q ≠ b q := by
      by_contra hc
      exact h (funext fun q => by_contra fun hq => hc ⟨q, hq⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by rw [if_neg hq])

lemma tensorOp_smul (c : Q → ℂ) (M : Q → Matrix Bool Bool ℂ) :
    tensorOp (fun q => c q • M q) = (∏ q, c q) • tensorOp M := by
  ext a b
  simp only [tensorOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma trace_tensorOp (M : Q → Matrix Bool Bool ℂ) :
    (tensorOp M).trace = ∏ q, (M q).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorOp, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma tensorOp_conjTranspose (M : Q → Matrix Bool Bool ℂ) :
    (tensorOp M)ᴴ = tensorOp (fun q => (M q)ᴴ) := by
  ext a b
  simp only [tensorOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [star_prod]

/-- The commutation sign of two single-qubit Paulis. -/
def sgn (a b : Fin 4) : ℂ := if a = 0 ∨ b = 0 ∨ a = b then 1 else -1

lemma pauli1_comm (a b : Fin 4) : pauli1 a * pauli1 b = sgn a b • (pauli1 b * pauli1 a) := by
  ext i j
  fin_cases a <;> fin_cases b <;> cases i <;> cases j <;>
    simp [pauli1, sgn, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.mul_apply, Fintype.sum_bool]

lemma pauli1_sq (a : Fin 4) : pauli1 a * pauli1 a = 1 := by
  ext i j
  fin_cases a <;> cases i <;> cases j <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.mul_apply, Fintype.sum_bool]

lemma pauli1_herm (a : Fin 4) : (pauli1 a)ᴴ = pauli1 a := by
  ext i j
  fin_cases a <;> cases i <;> cases j <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ]

lemma pauliOp_mul_comm (P P' : PauliWord Q) :
    pauliOp P * pauliOp P' = (∏ q, sgn (P q) (P' q)) • (pauliOp P' * pauliOp P) := by
  unfold pauliOp
  rw [tensorOp_mul, tensorOp_mul, ← tensorOp_smul]
  congr 1
  funext q
  exact pauli1_comm _ _

lemma pauliOp_sq (P : PauliWord Q) : pauliOp P * pauliOp P = 1 := by
  unfold pauliOp
  rw [tensorOp_mul]
  simp only [pauli1_sq]
  exact tensorOp_one

lemma pauliOp_herm (P : PauliWord Q) : (pauliOp P)ᴴ = pauliOp P := by
  unfold pauliOp
  rw [tensorOp_conjTranspose]
  simp only [pauli1_herm]

lemma pauliOp_commute (P P' : PauliWord Q) (h : ∀ q, sgn (P q) (P' q) = 1) :
    Commute (pauliOp P) (pauliOp P') := by
  unfold Commute SemiconjBy
  rw [pauliOp_mul_comm]
  simp [h]

lemma pauliOp_anticomm (P P' : PauliWord Q) (q₀ : Q) (h0 : sgn (P q₀) (P' q₀) = -1)
    (h : ∀ q, q ≠ q₀ → sgn (P q) (P' q) = 1) :
    pauliOp P * pauliOp P' = -(pauliOp P' * pauliOp P) := by
  rw [pauliOp_mul_comm, Finset.prod_eq_single q₀ (fun q _ hq => h q hq) (by simp), h0, neg_one_smul]

lemma sgn_zero_left (b : Fin 4) : sgn 0 b = 1 := by simp [sgn]
lemma sgn_zero_right (a : Fin 4) : sgn a 0 = 1 := by simp [sgn]
lemma sgn_self (a : Fin 4) : sgn a a = 1 := by simp [sgn]

end Generic

section Words

variable {D L m : ℕ}

instance instFintypeCfg (D L m : ℕ) : Fintype (Ent35Qubit D L m → Bool) := Pi.instFintype
instance instDecEqCfg (D L m : ℕ) : DecidableEq (Ent35Qubit D L m → Bool) :=
  Fintype.decidablePiFintype

/-- Membership in the support of `Q_{x,i}`. -/
lemma mem_supp_Q (x : Fin D → Fin L) (i : Fin m) (q : Ent35Qubit D L m) :
    q ∈ pauliSupport (ent35WordQ x i) ↔
      ∃ x' p l, q = Sum.inl (x', p, l) ∧ x' = x ∧ (p.1.2 = i ∨ p.1.1 = i) := by
  simp only [pauliSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases q with ⟨x', p, l⟩ | ⟨y, j⟩
  · simp only [ent35WordQ]
    constructor
    · intro h
      refine ⟨x', p, l, rfl, ?_⟩
      by_cases h1 : x' = x ∧ p.1.2 = i
      · exact ⟨h1.1, Or.inl h1.2⟩
      · by_cases h2 : x' = x ∧ p.1.1 = i
        · exact ⟨h2.1, Or.inr h2.2⟩
        · simp [h1, h2] at h
    · rintro ⟨x'', p', l', heq, hx, hp⟩
      simp only [Sum.inl.injEq, Prod.mk.injEq] at heq
      obtain ⟨h1, h2, h3⟩ := heq
      subst h1 h2 h3
      rcases hp with hp | hp
      · rw [if_pos ⟨hx, hp⟩]; decide
      · by_cases h1 : x' = x ∧ p.1.2 = i
        · rw [if_pos h1]; decide
        · rw [if_neg h1, if_pos ⟨hx, hp⟩]; decide
  · simp only [ent35WordQ]
    constructor
    · intro h; exact absurd rfl h
    · rintro ⟨x'', p', l', heq, _⟩
      exact absurd heq (by simp)

lemma card_supp_Q (x : Fin D → Fin L) (i : Fin m) :
    (pauliSupport (ent35WordQ x i)).card ≤ (m - 1) * 2 := by
  let f : Ent35Qubit D L m → Fin m × Fin 2 := fun q => match q with
    | Sum.inl (_, p, l) => (if p.1.2 = i then p.1.1 else p.1.2, l)
    | Sum.inr _ => (i, 0)
  have hmaps : ∀ q ∈ pauliSupport (ent35WordQ x i), f q ∈ (Finset.univ.erase i) ×ˢ Finset.univ := by
    intro q hq
    rw [mem_supp_Q] at hq
    obtain ⟨x', p, l, rfl, _, hp⟩ := hq
    simp only [f, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hb : p.1.2 = i
    · rw [if_pos hb]
      intro h; have := p.2; rw [h, hb] at this; exact lt_irrefl _ this
    · rw [if_neg hb]
      intro h
      rcases hp with hp | hp
      · exact hb hp
      · have := p.2; rw [hp, h] at this; exact lt_irrefl _ this
  have hinj : Set.InjOn f (pauliSupport (ent35WordQ x i) : Set (Ent35Qubit D L m)) := by
    intro q hq q' hq' hff
    rw [Finset.mem_coe, mem_supp_Q] at hq hq'
    obtain ⟨x1, p1, l1, rfl, hx1, hp1⟩ := hq
    obtain ⟨x2, p2, l2, rfl, hx2, hp2⟩ := hq'
    simp only [f, Prod.mk.injEq] at hff
    obtain ⟨hother, hl⟩ := hff
    have hpp : p1 = p2 := by
      have h1 := p1.2
      have h2 := p2.2
      apply Subtype.ext
      by_cases hb1 : p1.1.2 = i <;> by_cases hb2 : p2.1.2 = i
      · rw [if_pos hb1, if_pos hb2] at hother
        exact Prod.ext hother (hb1.trans hb2.symm)
      · rw [if_pos hb1, if_neg hb2] at hother
        have ha2 : p2.1.1 = i := hp2.resolve_left hb2
        exfalso
        -- p1 = (p2.2, i) and p2 = (i, p2.2): contradiction with orders
        rw [hother, hb1] at h1
        rw [ha2] at h2
        exact lt_asymm h1 h2
      · rw [if_neg hb1, if_pos hb2] at hother
        have ha1 : p1.1.1 = i := hp1.resolve_left hb1
        exfalso
        rw [← hother, hb2] at h2
        rw [ha1] at h1
        exact lt_asymm h1 h2
      · rw [if_neg hb1, if_neg hb2] at hother
        have ha1 : p1.1.1 = i := hp1.resolve_left hb1
        have ha2 : p2.1.1 = i := hp2.resolve_left hb2
        exact Prod.ext (ha1.trans ha2.symm) hother
    rw [hx1, hx2, hpp, hl]
  calc (pauliSupport (ent35WordQ x i)).card
      ≤ ((Finset.univ.erase i) ×ˢ (Finset.univ : Finset (Fin 2))).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ = (m - 1) * 2 := by
        rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Finset.card_univ, Fintype.card_fin, Fintype.card_fin]


/-- Copy `ℓ` of `Q_{x,i}`. -/
def wA (ℓ : Fin 2) (x : Fin D → Fin L) (i : Fin m) : PauliWord (Ent35Qubit D L m)
  | Sum.inl (x', p, ℓ') =>
      if ℓ' = ℓ ∧ x' = x ∧ p.1.2 = i then 3 else if ℓ' = ℓ ∧ x' = x ∧ p.1.1 = i then 1 else 0
  | Sum.inr _ => 0

/-- `Z_{c_{y,i}}`. -/
def wZ (y : Fin D → Fin L) (i : Fin m) : PauliWord (Ent35Qubit D L m)
  | Sum.inl _ => 0
  | Sum.inr (y', i') => if y' = y ∧ i' = i then 3 else 0

lemma pauli1_zero : pauli1 0 = 1 := by simp [pauli1]

lemma Q_split (x : Fin D → Fin L) (i : Fin m) :
    pauliOp (ent35WordQ x i) = pauliOp (wA 0 x i) * pauliOp (wA 1 x i) := by
  unfold pauliOp
  rw [tensorOp_mul]
  congr 1
  funext q
  rcases q with ⟨x', p, ℓ⟩ | ⟨y, j⟩
  · fin_cases ℓ
    · have h1 : wA 1 x i (Sum.inl (x', p, 0)) = 0 := by simp [wA]
      have h0 : wA 0 x i (Sum.inl (x', p, 0)) = ent35WordQ x i (Sum.inl (x', p, 0)) := by
        simp [wA, ent35WordQ]
      simp only [Fin.zero_eta, Fin.isValue] at h0 h1 ⊢
      rw [h1, h0, pauli1_zero, Matrix.mul_one]
    · have h0 : wA 0 x i (Sum.inl (x', p, 1)) = 0 := by simp [wA]
      have h1 : wA 1 x i (Sum.inl (x', p, 1)) = ent35WordQ x i (Sum.inl (x', p, 1)) := by
        simp [wA, ent35WordQ]
      simp only [Fin.mk_one, Fin.isValue] at h0 h1 ⊢
      rw [h1, h0, pauli1_zero, Matrix.one_mul]
  · simp [wA, ent35WordQ, pauli1_zero]

lemma QZ_split (x y : Fin D → Fin L) (i : Fin m) :
    pauliOp (ent35WordQZ x y i) = pauliOp (ent35WordQ x i) * pauliOp (wZ y i) := by
  unfold pauliOp
  rw [tensorOp_mul]
  congr 1
  funext q
  rcases q with r | ⟨y', j⟩
  · simp [wZ, ent35WordQZ, pauli1_zero]
  · simp [wZ, ent35WordQZ, ent35WordQ, pauli1_zero]

lemma wA_comm_of_ne_copy (ℓ ℓ' : Fin 2) (hℓ : ℓ ≠ ℓ') (x x' : Fin D → Fin L) (i i' : Fin m) :
    Commute (pauliOp (wA ℓ x i)) (pauliOp (wA ℓ' x' i')) := by
  apply pauliOp_commute
  intro q
  rcases q with ⟨x'', p, ℓ''⟩ | _
  · by_cases h : ℓ'' = ℓ
    · have : wA ℓ' x' i' (Sum.inl (x'', p, ℓ'')) = 0 := by
        simp only [wA]; rw [if_neg (fun h' => hℓ (h.symm.trans h'.1)),
          if_neg (fun h' => hℓ (h.symm.trans h'.1))]
      rw [this]; exact sgn_zero_right _
    · have : wA ℓ x i (Sum.inl (x'', p, ℓ'')) = 0 := by
        simp only [wA]; rw [if_neg (fun h' => h h'.1), if_neg (fun h' => h h'.1)]
      rw [this]; exact sgn_zero_left _
  · simp [wA, sgn]

lemma wA_comm_of_ne_site (ℓ ℓ' : Fin 2) (x x' : Fin D → Fin L) (hx : x ≠ x') (i i' : Fin m) :
    Commute (pauliOp (wA ℓ x i)) (pauliOp (wA ℓ' x' i')) := by
  apply pauliOp_commute
  intro q
  rcases q with ⟨x'', p, ℓ''⟩ | _
  · by_cases h : x'' = x
    · have : wA ℓ' x' i' (Sum.inl (x'', p, ℓ'')) = 0 := by
        simp only [wA]; rw [if_neg (fun h' => hx (h.symm.trans h'.2.1)),
          if_neg (fun h' => hx (h.symm.trans h'.2.1))]
      rw [this]; exact sgn_zero_right _
    · have : wA ℓ x i (Sum.inl (x'', p, ℓ'')) = 0 := by
        simp only [wA]; rw [if_neg (fun h' => h h'.2.1), if_neg (fun h' => h h'.2.1)]
      rw [this]; exact sgn_zero_left _
  · simp [wA, sgn]

/-- The pair `{i, j}` as an ordered pair. -/
def pr (i j : Fin m) (h : i ≠ j) : {p : Fin m × Fin m // p.1 < p.2} :=
  if hij : i < j then ⟨(i, j), hij⟩ else ⟨(j, i), lt_of_le_of_ne (not_lt.mp hij) (Ne.symm h)⟩

lemma pair_eq (i j : Fin m) (h : i ≠ j) (p : {p : Fin m × Fin m // p.1 < p.2})
    (hi : p.1.2 = i ∨ p.1.1 = i) (hj : p.1.2 = j ∨ p.1.1 = j) : p = pr i j h := by
  have hp := p.2
  unfold pr
  split_ifs with hij
  · apply Subtype.ext
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact absurd (hi.symm.trans hj) h
    · rw [hi, hj] at hp; exact absurd (lt_trans hp hij) (lt_irrefl _)
    · exact Prod.ext hi hj
    · exact absurd (hi.symm.trans hj) h
  · apply Subtype.ext
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact absurd (hi.symm.trans hj) h
    · exact Prod.ext hj hi
    · rw [hi, hj] at hp; exact absurd hp hij
    · exact absurd (hi.symm.trans hj) h

lemma wA_anticomm (ℓ : Fin 2) (x : Fin D → Fin L) (i j : Fin m) (h : i ≠ j) :
    pauliOp (wA ℓ x i) * pauliOp (wA ℓ x j) = -(pauliOp (wA ℓ x j) * pauliOp (wA ℓ x i)) := by
  apply pauliOp_anticomm _ _ (Sum.inl (x, pr i j h, ℓ))
  · unfold pr
    split_ifs with hij
    · simp [wA, sgn, h, Ne.symm h]
    · simp [wA, sgn, h, Ne.symm h]
  · intro q hq
    rcases q with ⟨x'', p, ℓ''⟩ | _
    · by_cases h1 : ℓ'' = ℓ ∧ x'' = x ∧ (p.1.2 = i ∨ p.1.1 = i)
      · by_cases h2 : (p.1.2 = j ∨ p.1.1 = j)
        · exfalso; apply hq
          obtain ⟨hl, hx, hi⟩ := h1
          rw [hl, hx, pair_eq i j h p hi h2]
        · have : wA ℓ x j (Sum.inl (x'', p, ℓ'')) = 0 := by
            simp only [wA]
            rw [if_neg (fun h' => h2 (Or.inl h'.2.2)), if_neg (fun h' => h2 (Or.inr h'.2.2))]
          rw [this]; exact sgn_zero_right _
      · have : wA ℓ x i (Sum.inl (x'', p, ℓ'')) = 0 := by
          simp only [wA]
          rw [if_neg (fun h' => h1 ⟨h'.1, h'.2.1, Or.inl h'.2.2⟩),
            if_neg (fun h' => h1 ⟨h'.1, h'.2.1, Or.inr h'.2.2⟩)]
        rw [this]; exact sgn_zero_left _
    · simp [wA, sgn]

lemma wA_wZ_comm (ℓ : Fin 2) (x y : Fin D → Fin L) (i i' : Fin m) :
    Commute (pauliOp (wA ℓ x i)) (pauliOp (wZ y i')) := by
  apply pauliOp_commute
  intro q
  rcases q with _ | _ <;> simp [wA, wZ, sgn]

lemma wZ_comm (y y' : Fin D → Fin L) (i i' : Fin m) :
    Commute (pauliOp (wZ y i)) (pauliOp (wZ y' i')) := by
  apply pauliOp_commute
  intro q
  rcases q with _ | ⟨y'', j⟩
  · simp [wZ, sgn]
  · simp only [wZ]; split_ifs <;> simp [sgn]

/-- `Q_{x,i}` and `Q_{x',i'}` commute. -/
lemma Q_comm (x x' : Fin D → Fin L) (i i' : Fin m) :
    Commute (pauliOp (ent35WordQ x i)) (pauliOp (ent35WordQ x' i')) := by
  rw [Q_split, Q_split]
  have c01 := wA_comm_of_ne_copy (D := D) (L := L) (m := m) 0 1 (by decide)
  have c10 := wA_comm_of_ne_copy (D := D) (L := L) (m := m) 1 0 (by decide)
  by_cases hx : x = x'
  · subst hx
    by_cases hi : i = i'
    · subst hi; exact Commute.refl _
    · have a0 := wA_anticomm 0 x i i' hi
      have a1 := wA_anticomm 1 x i i' hi
      have e1 := (c01 x x i' i).eq
      have e2 := (c10 x x i i').eq
      have e3 := (c01 x x i i').eq
      have e4 := (c10 x x i' i).eq
      unfold Commute SemiconjBy
      -- A0 A1 B0 B1 = A0 B0 A1 B1 = (−B0 A0)(−B1 A1) = B0 A0 B1 A1 = B0 B1 A0 A1
      calc pauliOp (wA 0 x i) * pauliOp (wA 1 x i) * (pauliOp (wA 0 x i') * pauliOp (wA 1 x i'))
          = pauliOp (wA 0 x i) * (pauliOp (wA 1 x i) * pauliOp (wA 0 x i')) * pauliOp (wA 1 x i') := by
            simp only [Matrix.mul_assoc]
        _ = pauliOp (wA 0 x i) * (pauliOp (wA 0 x i') * pauliOp (wA 1 x i)) * pauliOp (wA 1 x i') := by
            rw [e2]
        _ = (pauliOp (wA 0 x i) * pauliOp (wA 0 x i')) * (pauliOp (wA 1 x i) * pauliOp (wA 1 x i')) := by
            simp only [Matrix.mul_assoc]
        _ = (pauliOp (wA 0 x i') * pauliOp (wA 0 x i)) * (pauliOp (wA 1 x i') * pauliOp (wA 1 x i)) := by
            rw [a0, a1, neg_mul_neg]
        _ = pauliOp (wA 0 x i') * (pauliOp (wA 0 x i) * pauliOp (wA 1 x i')) * pauliOp (wA 1 x i) := by
            simp only [Matrix.mul_assoc]
        _ = pauliOp (wA 0 x i') * (pauliOp (wA 1 x i') * pauliOp (wA 0 x i)) * pauliOp (wA 1 x i) := by
            rw [e3]
        _ = pauliOp (wA 0 x i') * pauliOp (wA 1 x i') * (pauliOp (wA 0 x i) * pauliOp (wA 1 x i)) := by
            simp only [Matrix.mul_assoc]
  · exact ((wA_comm_of_ne_site 0 0 x x' hx i i').mul_left
      (wA_comm_of_ne_site 1 0 x x' hx i i')).mul_right
      ((wA_comm_of_ne_site 0 1 x x' hx i i').mul_left (wA_comm_of_ne_site 1 1 x x' hx i i'))

lemma Q_Z_comm (x y : Fin D → Fin L) (i i' : Fin m) :
    Commute (pauliOp (ent35WordQ x i)) (pauliOp (wZ y i')) := by
  rw [Q_split]
  exact (wA_wZ_comm 0 x y i i').mul_left (wA_wZ_comm 1 x y i i')

end Words

end T35

namespace T35

section Main

variable {D L m : ℕ}

lemma coeff_cases (a : ℝ) (J : (Fin D → Fin L) → (Fin D → Fin L) → ℝ)
    (P : PauliWord (Ent35Qubit D L m)) (hP : ent35Coeff D L m a J P ≠ 0) :
    (∃ x i, P = ent35WordQ x i) ∨ (∃ x y i, P = ent35WordQZ x y i) := by
  by_cases h1 : ∃ x i, P = ent35WordQ x i
  · exact Or.inl h1
  by_cases h2 : ∃ x y i, P = ent35WordQZ x y i
  · exact Or.inr h2
  exfalso; apply hP
  unfold ent35Coeff
  have e1 : (∑ x, ∑ i : Fin m, if P = ent35WordQ x i then -a else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun i _ => if_neg (fun h => h1 ⟨x, i, h⟩)
  have e2 : (∑ x, ∑ y, ∑ i : Fin m, if P = ent35WordQZ x y i then -J x y else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun i _ =>
      if_neg (fun h => h2 ⟨x, y, i, h⟩)
  rw [e1, e2, add_zero]

lemma op_commute (a : ℝ) (J : (Fin D → Fin L) → (Fin D → Fin L) → ℝ) :
    IsCommutingPauli (ent35Coeff D L m a J) := by
  intro P P' hP hP'
  rcases coeff_cases a J P hP with ⟨x, i, rfl⟩ | ⟨x, y, i, rfl⟩ <;>
    rcases coeff_cases a J P' hP' with ⟨x', i', rfl⟩ | ⟨x', y', i', rfl⟩
  · exact Q_comm x x' i i'
  · rw [QZ_split]; exact (Q_comm x x' i i').mul_right (Q_Z_comm x y' i i')
  · rw [QZ_split]; exact (Q_comm x x' i i').mul_left (Q_Z_comm x' y i' i).symm
  · rw [QZ_split, QZ_split]
    exact ((Q_comm x x' i i').mul_right (Q_Z_comm x y' i i')).mul_left
      ((Q_Z_comm x' y i' i).symm.mul_right (wZ_comm y y' i i'))

lemma op_support (hm : 2 ≤ m) (a : ℝ) (J : (Fin D → Fin L) → (Fin D → Fin L) → ℝ) :
    ∀ P, ent35Coeff D L m a J P ≠ 0 → (pauliSupport P).card ≤ 2 * m - 1 := by
  intro P hP
  rcases coeff_cases a J P hP with ⟨x, i, rfl⟩ | ⟨x, y, i, rfl⟩
  · have := card_supp_Q (D := D) (L := L) x i
    omega
  · have hsub : pauliSupport (ent35WordQZ x y i) ⊆
        insert (Sum.inr (y, i)) (pauliSupport (ent35WordQ x i)) := by
      intro q hq
      simp only [pauliSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rw [Finset.mem_insert]
      rcases q with r | ⟨y', i'⟩
      · right
        simp only [pauliSupport, Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [ent35WordQZ] using hq
      · left
        simp only [ent35WordQZ] at hq
        by_cases h : y' = y ∧ i' = i
        · rw [h.1, h.2]
        · exact absurd (if_neg h) hq
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le (Sum.inr (y, i) : Ent35Qubit D L m) (pauliSupport (ent35WordQ x i))
    have h3 := card_supp_Q (D := D) (L := L) x i
    omega

lemma ham_eq (a : ℝ) (J : (Fin D → Fin L) → (Fin D → Fin L) → ℝ) :
    ham (ent35Coeff D L m a J) =
      ∑ x, ∑ i : Fin m, ((-a : ℝ) : ℂ) • pauliOp (ent35WordQ x i) +
        ∑ x, ∑ y, ∑ i : Fin m, ((-J x y : ℝ) : ℂ) • pauliOp (ent35WordQZ x y i) := by
  unfold ham ent35Coeff
  simp only [Complex.ofReal_add, Complex.ofReal_sum, add_smul, Finset.sum_add_distrib,
    Finset.sum_smul]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_zero, ite_smul, zero_smul]
    rw [Finset.sum_ite_eq']
    simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_zero, ite_smul, zero_smul]
    rw [Finset.sum_ite_eq']
    simp

end Main

end T35

namespace T35

section Analytic

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
lemma exp_hasSum (X : Matrix ι ι ℂ) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n) (NormedSpace.exp X) :=
  open scoped Matrix.Norms.Operator in NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X

lemma exp_mul_of_mul_eq_zero (X P : Matrix ι ι ℂ) (h : X * P = 0) :
    NormedSpace.exp X * P = P := by
  have h1 := (exp_hasSum X).mul_right P
  have h2 : (fun n : ℕ => ((n.factorial : ℂ)⁻¹ • X ^ n) * P) = fun n => if n = 0 then P else 0 := by
    funext n
    rcases n with _ | k
    · simp
    · rw [if_neg (Nat.succ_ne_zero k), Matrix.smul_mul, pow_succ, Matrix.mul_assoc, h,
        Matrix.mul_zero, smul_zero]
  rw [h2] at h1
  exact h1.unique (hasSum_ite_eq 0 P)

lemma exp_smul_invol (Q : Matrix ι ι ℂ) (hQ : Q * Q = 1) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • Q) = ((Real.cosh t : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
      ((Real.sinh t : ℝ) : ℂ) • Q := by
  have hpow2 : ∀ k : ℕ, Q ^ (2 * k) = 1 := by
    intro k; rw [pow_mul, sq, hQ, one_pow]
  have hc : HasSum (fun k : ℕ => (((t ^ (2 * k) / (2 * k).factorial : ℝ)) : ℂ) • (1 : Matrix ι ι ℂ))
      (((Real.cosh t : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) :=
    (Complex.hasSum_ofReal.mpr (Real.hasSum_cosh t)).smul_const _
  have hs : HasSum (fun k : ℕ => (((t ^ (2 * k + 1) / (2 * k + 1).factorial : ℝ)) : ℂ) • Q)
      (((Real.sinh t : ℝ) : ℂ) • Q) :=
    (Complex.hasSum_ofReal.mpr (Real.hasSum_sinh t)).smul_const _
  have hsum := HasSum.even_add_odd (f := fun n : ℕ => ((n.factorial : ℂ)⁻¹) • ((t : ℂ) • Q) ^ n)
    (by
      convert hc using 1
      funext k
      rw [smul_pow, hpow2, smul_smul]
      congr 1
      push_cast; ring)
    (by
      convert hs using 1
      funext k
      rw [smul_pow, pow_succ Q (2 * k), hpow2, Matrix.one_mul, smul_smul]
      congr 1
      push_cast; ring)
  exact (exp_hasSum _).unique hsum

/-- `Re Tr(P B) ≥ 0` for positive semidefinite `P`, `B`. -/
lemma re_trace_mul_psd {P B : Matrix ι ι ℂ} (hP : P.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (P * B).trace.re := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hP
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have e : (Matrix.vecMulVec (v i) (star (v i)) * B).trace = star (v i) ⬝ᵥ (B *ᵥ v i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
      Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  exact (Complex.nonneg_iff.1 (hB.dotProduct_mulVec_nonneg _)).1

/-- Variance inequality: `(Re Tr ρO)² ≤ Re Tr(ρ O O)` for a density matrix and Hermitian `O`. -/
lemma variance_le {ρ O : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hO : Oᴴ = O) : ((ρ * O).trace.re) ^ 2 ≤ (ρ * (O * O)).trace.re := by
  set c : ℝ := (ρ * O).trace.re with hc
  have hpsd : ((O - (c : ℂ) • 1)ᴴ * (O - (c : ℂ) • 1)).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self _
  have hH : (O - (c : ℂ) • 1)ᴴ = O - (c : ℂ) • 1 := by
    rw [Matrix.conjTranspose_sub, hO, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  rw [hH] at hpsd
  have h := re_trace_mul_psd hρ hpsd
  have e : (O - (c : ℂ) • 1) * (O - (c : ℂ) • 1) =
      O * O - (c : ℂ) • O - (c : ℂ) • O + ((c : ℂ) * (c : ℂ)) • 1 := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
    abel
  rw [e] at h
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.mul_one, htr] at h
  simp only [Complex.add_re, Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im, mul_one, mul_zero, sub_zero] at h
  rw [← hc] at h
  nlinarith

/-- For pairwise anticommuting Hermitian involutions, `Σ_i ⟨A_i⟩² ≤ 1` in every state. -/
lemma anticomm_bound {k : ℕ} {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (A : Fin k → Matrix ι ι ℂ) (hH : ∀ i, (A i)ᴴ = A i) (hsq : ∀ i, A i * A i = 1)
    (hac : ∀ i j, i ≠ j → A i * A j = -(A j * A i)) :
    ∑ i, ((ρ * A i).trace.re) ^ 2 ≤ 1 := by
  set r : Fin k → ℝ := fun i => (ρ * A i).trace.re with hr
  set S := ∑ i, r i ^ 2 with hS
  set O := ∑ i, ((r i : ℝ) : ℂ) • A i with hOdef
  have hOH : Oᴴ = O := by
    rw [hOdef, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_smul, hH]; simp
  have hOO : O * O = ((S : ℝ) : ℂ) • 1 := by
    have expand : O * O = ∑ i, ∑ j, ((r i : ℂ) * (r j : ℂ)) • (A i * A j) := by
      rw [hOdef, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [expand]
    have hpair : ∀ i j, A i * A j + A j * A i = if i = j then (2 : ℂ) • (1 : Matrix ι ι ℂ) else 0 := by
      intro i j
      by_cases h : i = j
      · subst h; rw [if_pos rfl, hsq, two_smul]
      · rw [if_neg h, hac i j h, neg_add_cancel]
    set T := ∑ i, ∑ j, ((r i : ℂ) * (r j : ℂ)) • (A i * A j) with hT
    have hT2 : T + T = ∑ i, ((r i : ℂ) * (r i : ℂ)) • ((2 : ℂ) • (1 : Matrix ι ι ℂ)) := by
      have hswap : T = ∑ i, ∑ j, ((r i : ℂ) * (r j : ℂ)) • (A j * A i) := by
        rw [hT, Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
      conv_lhs => arg 2; rw [hswap]
      rw [hT, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      simp only [← smul_add, hpair, smul_ite, smul_zero]
      rw [Finset.sum_ite_eq]
      simp
    have hT1 : T = ∑ i, ((r i : ℂ) * (r i : ℂ)) • (1 : Matrix ι ι ℂ) := by
      have h2 : (2 : ℂ) • T = (2 : ℂ) • ∑ i, ((r i : ℂ) * (r i : ℂ)) • (1 : Matrix ι ι ℂ) := by
        rw [two_smul, hT2, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_comm]
      exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h2
    rw [hT1, ← Finset.sum_smul]
    congr 1
    rw [hS]; push_cast
    exact Finset.sum_congr rfl fun i _ => by ring
  have hmean : (ρ * O).trace.re = S := by
    rw [hOdef, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, sq]
  have hvar := variance_le hρ htr hOH
  rw [hmean, hOO, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, htr, smul_eq_mul, mul_one,
    Complex.ofReal_re] at hvar
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith

end Analytic

end T35

namespace T35

section Product

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma tensorOp_psd (M : Q → Matrix Bool Bool ℂ) (hM : ∀ q, (M q).PosSemidef) :
    (tensorOp M).PosSemidef := by
  have hB : ∀ q, M q = (CFC.sqrt (M q))ᴴ * CFC.sqrt (M q) := by
    intro q
    have h0 : (0 : Matrix Bool Bool ℂ) ≤ M q := Matrix.nonneg_iff_posSemidef.mpr (hM q)
    have hs : (CFC.sqrt (M q)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    rw [hs.isHermitian.eq, CFC.sqrt_mul_sqrt_self _ h0]
  have : tensorOp M = (tensorOp fun q => CFC.sqrt (M q))ᴴ * tensorOp fun q => CFC.sqrt (M q) := by
    rw [tensorOp_conjTranspose, tensorOp_mul]
    congr 1; funext q; exact hB q
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma trace_tensorOp_mul (M N : Q → Matrix Bool Bool ℂ) :
    (tensorOp M * tensorOp N).trace = ∏ q, (M q * N q).trace := by
  rw [tensorOp_mul, trace_tensorOp]

lemma factor (ρs M N : Q → Matrix Bool Bool ℂ) (htr : ∀ q, (ρs q).trace = 1)
    (h : ∀ q, M q = 1 ∨ N q = 1) :
    (tensorOp ρs * (tensorOp M * tensorOp N)).trace =
      (tensorOp ρs * tensorOp M).trace * (tensorOp ρs * tensorOp N).trace := by
  rw [tensorOp_mul M N, trace_tensorOp_mul, trace_tensorOp_mul, trace_tensorOp_mul,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  rcases h q with h1 | h1
  · rw [h1, Matrix.one_mul, Matrix.mul_one, htr, one_mul]
  · rw [h1, Matrix.mul_one, Matrix.mul_one, htr, mul_one]

lemma trace_mul_im {ι : Type} [Fintype ι] [DecidableEq ι] {ρ A : Matrix ι ι ℂ}
    (hρ : ρᴴ = ρ) (hA : Aᴴ = A) : (ρ * A).trace.im = 0 := by
  have h : star ((ρ * A).trace) = (ρ * A).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ, hA, Matrix.trace_mul_comm]
  have := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at this
  linarith

end Product

section Witness

variable {D L m : ℕ}

/-- `|0⟩⟨0|`. -/
def proj0 : Matrix Bool Bool ℂ := Matrix.diagonal fun b => if b then 0 else 1

/-- The single-qubit factors of `Π_c`: `|0⟩⟨0|` on every control qubit, identity elsewhere. -/
def pcF : Ent35Qubit D L m → Matrix Bool Bool ℂ
  | Sum.inl _ => 1
  | Sum.inr _ => proj0

/-- The projector `Π_c` of all control qubits onto `|0⟩`. -/
noncomputable def Pc : Op (Ent35Qubit D L m) := tensorOp (pcF (D := D) (L := L) (m := m))

lemma proj0_psd : proj0.PosSemidef :=
  Matrix.PosSemidef.diagonal (fun b => by cases b <;> simp)

lemma Pc_psd : (Pc (D := D) (L := L) (m := m)).PosSemidef := by
  apply tensorOp_psd
  intro q; rcases q with _ | _
  · exact Matrix.PosSemidef.one
  · exact proj0_psd

/-- For a product state, `Σ_i Re Tr(ρ Q_{x,i} Π_c) ≤ Re Tr(ρ Π_c)`. -/
lemma product_bound (x : Fin D → Fin L) (ρs : Ent35Qubit D L m → Matrix Bool Bool ℂ)
    (hρs : ∀ q, (ρs q).PosSemidef ∧ (ρs q).trace = 1) :
    ∑ i : Fin m, (tensorOp ρs * (pauliOp (ent35WordQ x i) * Pc)).trace.re ≤
      (tensorOp ρs * Pc).trace.re := by
  have htr : ∀ q, (ρs q).trace = 1 := fun q => (hρs q).2
  have hρ : (tensorOp ρs).PosSemidef := tensorOp_psd ρs fun q => (hρs q).1
  have hρtr : (tensorOp ρs).trace = 1 := by
    rw [trace_tensorOp]; exact Finset.prod_eq_one fun q _ => htr q
  set t : Fin 2 → Fin m → ℝ := fun ℓ i => (tensorOp ρs * pauliOp (wA ℓ x i)).trace.re with ht
  set p := (tensorOp ρs * Pc).trace.re with hp
  have hp0 : 0 ≤ p := re_trace_mul_psd hρ Pc_psd
  have hfac : ∀ i, (tensorOp ρs * (pauliOp (ent35WordQ x i) * Pc)).trace.re = t 0 i * t 1 i * p := by
    intro i
    have e1 : pauliOp (ent35WordQ x i) * Pc =
        tensorOp (fun q => pauli1 (wA 0 x i q)) *
          (tensorOp (fun q => pauli1 (wA 1 x i q)) * tensorOp (pcF (D := D) (L := L) (m := m))) := by
      rw [Q_split, Matrix.mul_assoc]; rfl
    have h01 : ∀ q, pauli1 (wA 0 x i q) = 1 ∨
        pauli1 (wA 1 x i q) * pcF (D := D) (L := L) (m := m) q = 1 := by
      intro q; rcases q with ⟨x', p, ℓ⟩ | _
      · fin_cases ℓ
        · right; simp [wA, pcF, pauli1_zero]
        · left; simp [wA, pauli1_zero]
      · left; simp [wA, pauli1_zero]
    have h12 : ∀ q, pauli1 (wA 1 x i q) = 1 ∨ pcF (D := D) (L := L) (m := m) q = 1 := by
      intro q; rcases q with ⟨x', p, ℓ⟩ | _
      · right; rfl
      · left; simp [wA, pauli1_zero]
    have e2 : (tensorOp ρs * (pauliOp (ent35WordQ x i) * Pc)).trace =
        (tensorOp ρs * pauliOp (wA 0 x i)).trace * ((tensorOp ρs * pauliOp (wA 1 x i)).trace *
          (tensorOp ρs * Pc).trace) := by
      rw [e1, tensorOp_mul (fun q => pauli1 (wA 1 x i q)), factor ρs _ _ htr h01, ← tensorOp_mul,
        factor ρs _ _ htr h12]
      rfl
    have hH : (tensorOp ρs)ᴴ = tensorOp ρs := hρ.isHermitian
    have i0 := trace_mul_im hH (pauliOp_herm (wA 0 x i))
    have i1 := trace_mul_im hH (pauliOp_herm (wA 1 x i))
    have i2 := trace_mul_im hH (Pc_psd (D := D) (L := L) (m := m)).isHermitian.eq
    rw [e2]
    simp only [Complex.mul_re, Complex.mul_im, i0, i1, i2, mul_zero, sub_zero, zero_mul, add_zero]
    rw [ht, hp]; ring
  simp only [hfac]
  rw [← Finset.sum_mul]
  have hb : ∀ ℓ, ∑ i, t ℓ i ^ 2 ≤ 1 := by
    intro ℓ
    exact anticomm_bound hρ hρtr (fun i => pauliOp (wA ℓ x i)) (fun i => pauliOp_herm _)
      (fun i => pauliOp_sq _) (fun i j h => wA_anticomm ℓ x i j h)
  have hcs : (∑ i, t 0 i * t 1 i) ^ 2 ≤ (∑ i, t 0 i ^ 2) * (∑ i, t 1 i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h1 : ∑ i, t 0 i * t 1 i ≤ 1 := by
    have h0 : 0 ≤ ∑ i, t 0 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h0' : 0 ≤ ∑ i, t 1 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have : (∑ i, t 0 i * t 1 i) ^ 2 ≤ 1 := hcs.trans (by nlinarith [hb 0, hb 1])
    nlinarith
  nlinarith

/-- The witness `W = Σ_i Q_{x,i} Π_c − Π_c` has `Re Tr(σ W) ≤ 0` on separable states. -/
lemma separable_bound (x : Fin D → Fin L) (σ : Op (Ent35Qubit D L m)) (hσ : IsSeparable σ) :
    (σ * (∑ i : Fin m, pauliOp (ent35WordQ x i) * Pc - Pc)).trace.re ≤ 0 := by
  set W := ∑ i : Fin m, pauliOp (ent35WordQ x i) * Pc - Pc with hW
  have hconv : Convex ℝ {τ : Op (Ent35Qubit D L m) | (τ * W).trace.re ≤ 0} := by
    apply convex_halfSpace_le
    constructor
    · intro a b; rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
    · intro c a
      rw [Matrix.smul_mul, Matrix.trace_smul]
      simp [Complex.smul_re]
  have hsub : {τ : Op (Ent35Qubit D L m) | ∃ ρs : Ent35Qubit D L m → Matrix Bool Bool ℂ,
      (∀ q, (ρs q).PosSemidef ∧ (ρs q).trace = 1) ∧ τ = tensorOp ρs} ⊆
      {τ | (τ * W).trace.re ≤ 0} := by
    rintro τ ⟨ρs, hρs, rfl⟩
    show (tensorOp ρs * W).trace.re ≤ 0
    rw [hW, Matrix.mul_sub, Finset.mul_sum, Matrix.trace_sub, Matrix.trace_sum, Complex.sub_re,
      Complex.re_sum]
    have := product_bound x ρs hρs
    linarith
  exact convexHull_min hsub hconv hσ

end Witness

end T35

namespace T35

section MoreGeneric

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
lemma commute_exp {A X : Matrix ι ι ℂ} (h : Commute A X) : Commute A (NormedSpace.exp X) :=
  open scoped Matrix.Norms.Operator in h.exp_right

lemma exp_mul_exp_neg (X : Matrix ι ι ℂ) : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  rw [← Matrix.exp_add_of_commute X (-X) ((Commute.refl X).neg_right), add_neg_cancel,
    NormedSpace.exp_zero]

lemma re_trace_conjTranspose_mul_self_pos (B : Matrix ι ι ℂ) (hB : B ≠ 0) :
    0 < (Bᴴ * B).trace.re := by
  have e : (Bᴴ * B).trace.re = ∑ i, ∑ j, ‖B j i‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_re _
  rw [e]
  obtain ⟨j, i, hji⟩ : ∃ j i, B j i ≠ 0 := by
    by_contra hc
    apply hB
    ext j i
    by_contra h'
    exact hc ⟨j, i, h'⟩
  have hpos : 0 < ‖B j i‖ ^ 2 := by positivity
  calc (0 : ℝ) < ‖B j i‖ ^ 2 := hpos
    _ ≤ ∑ j', ‖B j' i‖ ^ 2 :=
        Finset.single_le_sum (f := fun j' => ‖B j' i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', ‖B j' i'‖ ^ 2 :=
        Finset.single_le_sum (f := fun i' => ∑ j', ‖B j' i'‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

end MoreGeneric

section TensorComm

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma tensorOp_commute (M N : Q → Matrix Bool Bool ℂ) (h : ∀ q, Commute (M q) (N q)) :
    Commute (tensorOp M) (tensorOp N) := by
  unfold Commute SemiconjBy
  rw [tensorOp_mul, tensorOp_mul]
  congr 1; funext q; exact (h q).eq

end TensorComm

section Gibbs

variable {D L m : ℕ}

lemma Q_Pc_comm (x : Fin D → Fin L) (i : Fin m) :
    Commute (pauliOp (ent35WordQ x i)) (Pc (D := D) (L := L) (m := m)) := by
  apply tensorOp_commute
  intro q; rcases q with _ | _
  · exact Commute.one_right _
  · simp only [ent35WordQ, pcF, pauli1_zero]; exact Commute.one_left _

lemma Z_Pc_comm (y : Fin D → Fin L) (i : Fin m) :
    Commute (pauliOp (wZ y i)) (Pc (D := D) (L := L) (m := m)) := by
  apply tensorOp_commute
  intro q; rcases q with _ | ⟨y', i'⟩
  · simp only [wZ, pcF, pauli1_zero]; exact Commute.one_left _
  · simp only [wZ, pcF]
    split_ifs
    · unfold Commute SemiconjBy
      ext a b; cases a <;> cases b <;>
        simp [pauli1, proj0, QAlgorithms.pauliZ, Matrix.mul_apply, Fintype.sum_bool]
    · rw [pauli1_zero]; exact Commute.one_left _

lemma Z_mul_Pc (y : Fin D → Fin L) (i : Fin m) :
    pauliOp (wZ y i) * Pc (D := D) (L := L) (m := m) = Pc := by
  unfold pauliOp Pc
  rw [tensorOp_mul]
  congr 1; funext q
  rcases q with _ | ⟨y', i'⟩
  · simp [wZ, pcF, pauli1_zero]
  · simp only [wZ, pcF]
    split_ifs
    · ext a b; cases a <;> cases b <;>
        simp [pauli1, proj0, QAlgorithms.pauliZ, Matrix.mul_apply, Fintype.sum_bool]
    · rw [pauli1_zero, Matrix.one_mul]

lemma Pc_ne_zero : (Pc (D := D) (L := L) (m := m)) ≠ 0 := by
  intro h
  have := congrFun (congrFun h (fun _ => false)) (fun _ => false)
  simp only [Pc, tensorOp, Matrix.of_apply, Matrix.zero_apply] at this
  rw [Finset.prod_eq_zero_iff] at this
  obtain ⟨q, _, hq⟩ := this
  rcases q with _ | _ <;> simp [pcF, proj0] at hq

lemma Pc_sq : (Pc (D := D) (L := L) (m := m)) * Pc = Pc := by
  unfold Pc
  rw [tensorOp_mul]
  congr 1; funext q
  rcases q with _ | _
  · simp [pcF]
  · simp only [pcF, proj0, Matrix.diagonal_mul_diagonal]
    congr 1; funext b; cases b <;> simp

end Gibbs

end T35

namespace T35

section Final

variable {D L m : ℕ}

/-- The anticommuting partner `R` of `Q_{x,i}`: one Pauli on the copy-0 qubit of the pair `{i, j}`. -/
def wR (x : Fin D → Fin L) (i j : Fin m) (h : i ≠ j) : PauliWord (Ent35Qubit D L m) :=
  fun q => if q = Sum.inl (x, pr i j h, 0) then (if i < j then 3 else 1) else 0

lemma R_anticomm (x : Fin D → Fin L) (i j : Fin m) (h : i ≠ j) :
    pauliOp (wR x i j h) * pauliOp (ent35WordQ x i) =
      -(pauliOp (ent35WordQ x i) * pauliOp (wR x i j h)) := by
  have h0 : pauliOp (wR x i j h) * pauliOp (wA 0 x i) = -(pauliOp (wA 0 x i) * pauliOp (wR x i j h)) := by
    apply pauliOp_anticomm _ _ (Sum.inl (x, pr i j h, 0))
    · simp only [wR]
      rw [if_pos trivial]
      by_cases hij : i < j
      · have hpr : pr i j h = ⟨(i, j), hij⟩ := by unfold pr; rw [dif_pos hij]
        rw [if_pos hij, hpr]
        simp [wA, sgn, h, Ne.symm h]
      · have hpr : pr i j h = ⟨(j, i), lt_of_le_of_ne (not_lt.mp hij) (Ne.symm h)⟩ := by
          unfold pr; rw [dif_neg hij]
        rw [if_neg hij, hpr]
        simp [wA, sgn, h, Ne.symm h]
    · intro q hq
      simp only [wR, if_neg hq]
      exact sgn_zero_left _
  have h1 : Commute (pauliOp (wR x i j h)) (pauliOp (wA 1 x i)) := by
    apply pauliOp_commute
    intro q
    by_cases hq : q = Sum.inl (x, pr i j h, 0)
    · subst hq; simp [wA, sgn]
    · simp only [wR, if_neg hq]; exact sgn_zero_left _
  rw [Q_split, ← Matrix.mul_assoc, h0, neg_mul, Matrix.mul_assoc, h1.eq, ← Matrix.mul_assoc]

lemma R_comm (x : Fin D → Fin L) (i j : Fin m) (h : i ≠ j) (x' : Fin D → Fin L) (i' : Fin m)
    (hne : ¬ (x' = x ∧ i' = i)) :
    Commute (pauliOp (wR x i j h)) (pauliOp (ent35WordQ x' i')) := by
  have h1 : ∀ ℓ : Fin 2, ℓ = 1 → Commute (pauliOp (wR x i j h)) (pauliOp (wA ℓ x' i')) := by
    intro ℓ hℓ
    apply pauliOp_commute
    intro q
    by_cases hq : q = Sum.inl (x, pr i j h, 0)
    · subst hq hℓ; simp [wA, sgn]
    · simp only [wR, if_neg hq]; exact sgn_zero_left _
  have h0 : Commute (pauliOp (wR x i j h)) (pauliOp (wA 0 x' i')) := by
    apply pauliOp_commute
    intro q
    by_cases hq : q = Sum.inl (x, pr i j h, 0)
    · subst hq
      simp only [wR, if_pos rfl, wA]
      by_cases hx : x = x'
      · subst hx
        have hi : i' ≠ i := fun h' => hne ⟨rfl, h'⟩
        unfold pr
        split_ifs <;> simp_all [sgn] <;> omega
      · simp [hx, sgn]
    · simp only [wR, if_neg hq]; exact sgn_zero_left _
  rw [Q_split]
  exact h0.mul_right (h1 1 rfl)

lemma R_Pc_comm (x : Fin D → Fin L) (i j : Fin m) (h : i ≠ j) :
    Commute (pauliOp (wR x i j h)) (Pc (D := D) (L := L) (m := m)) := by
  apply tensorOp_commute
  intro q
  rcases q with ⟨x', p, ℓ⟩ | _
  · simp only [pcF]; exact Commute.one_right _
  · simp only [wR, pcF]
    rw [if_neg (by simp), pauli1_zero]
    exact Commute.one_left _

end Final

end T35

namespace T35

section Main2

variable {D L m : ℕ}

noncomputable def Hp (a : ℝ) (J : (Fin D → Fin L) → (Fin D → Fin L) → ℝ) : Op (Ent35Qubit D L m) :=
  ∑ x, ∑ i : Fin m, ((-(a + ∑ y, J x y) : ℝ) : ℂ) • pauliOp (ent35WordQ x i)

noncomputable def Kop (J : (Fin D → Fin L) → (Fin D → Fin L) → ℝ) : Op (Ent35Qubit D L m) :=
  ∑ x, ∑ y, ∑ i : Fin m, ((-J x y : ℝ) : ℂ) • (pauliOp (ent35WordQ x i) * (pauliOp (wZ y i) - 1))

lemma H_split (a : ℝ) (J : (Fin D → Fin L) → (Fin D → Fin L) → ℝ) :
    ham (ent35Coeff D L m a J) = Hp a J + Kop J := by
  rw [ham_eq]
  simp only [QZ_split]
  unfold Hp Kop
  have e1 : ∀ x (i : Fin m), ((-(a + ∑ y, J x y) : ℝ) : ℂ) • pauliOp (ent35WordQ x i) =
      ((-a : ℝ) : ℂ) • pauliOp (ent35WordQ x i) +
        -∑ y, ((J x y : ℝ) : ℂ) • pauliOp (ent35WordQ x i) := by
    intro x i
    rw [← Finset.sum_smul, ← neg_smul, ← add_smul]
    congr 1; push_cast; ring
  have e2 : ∀ x y (i : Fin m), ((-J x y : ℝ) : ℂ) • (pauliOp (ent35WordQ x i) * (pauliOp (wZ y i) - 1)) =
      ((-J x y : ℝ) : ℂ) • (pauliOp (ent35WordQ x i) * pauliOp (wZ y i)) +
        ((J x y : ℝ) : ℂ) • pauliOp (ent35WordQ x i) := by
    intro x y i
    rw [Matrix.mul_sub, Matrix.mul_one, smul_sub, sub_eq_add_neg, ← neg_smul]
    congr 2; push_cast; ring
  simp only [e1, e2, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have e3 : ∑ x, ∑ i : Fin m, ∑ y, ((J x y : ℝ) : ℂ) • pauliOp (ent35WordQ x i) =
      ∑ x, ∑ y, ∑ i : Fin m, ((J x y : ℝ) : ℂ) • pauliOp (ent35WordQ x i) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [e3]; abel

lemma Hp_K_comm (a : ℝ) (J : (Fin D → Fin L) → (Fin D → Fin L) → ℝ) :
    Commute (Hp (m := m) a J) (Kop J) := by
  unfold Hp Kop
  refine Commute.sum_left _ _ _ fun x _ => Commute.sum_left _ _ _ fun i _ => ?_
  refine Commute.sum_right _ _ _ fun x' _ => Commute.sum_right _ _ _ fun y _ =>
    Commute.sum_right _ _ _ fun i' _ => ?_
  exact ((Q_comm x x' i i').mul_right ((Q_Z_comm x y i i').sub_right (Commute.one_right _))).smul_left _
    |>.smul_right _

lemma K_Pc (J : (Fin D → Fin L) → (Fin D → Fin L) → ℝ) : Kop (m := m) J * Pc = 0 := by
  unfold Kop
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.sub_mul, Z_mul_Pc, Matrix.one_mul, sub_self,
    Matrix.mul_zero, smul_zero]

/-- `H⁺` without the term of `(x, i)`. -/
noncomputable def Gop (a : ℝ) (J : (Fin D → Fin L) → (Fin D → Fin L) → ℝ) (x : Fin D → Fin L)
    (i : Fin m) : Op (Ent35Qubit D L m) :=
  ∑ x', ∑ i' : Fin m, if x' = x ∧ i' = i then 0 else
    ((-(a + ∑ y, J x' y) : ℝ) : ℂ) • pauliOp (ent35WordQ x' i')

lemma Hp_eq (a : ℝ) (J : (Fin D → Fin L) → (Fin D → Fin L) → ℝ) (x : Fin D → Fin L) (i : Fin m) :
    Hp a J = ((-(a + ∑ y, J x y) : ℝ) : ℂ) • pauliOp (ent35WordQ x i) + Gop a J x i := by
  unfold Hp Gop
  have hsplit : ∀ x' (i' : Fin m), ((-(a + ∑ y, J x' y) : ℝ) : ℂ) • pauliOp (ent35WordQ x' i') =
      (if x' = x ∧ i' = i then ((-(a + ∑ y, J x y) : ℝ) : ℂ) • pauliOp (ent35WordQ x i) else 0) +
      (if x' = x ∧ i' = i then 0 else ((-(a + ∑ y, J x' y) : ℝ) : ℂ) • pauliOp (ent35WordQ x' i')) := by
    intro x' i'
    by_cases h : x' = x ∧ i' = i
    · rw [if_pos h, if_pos h, add_zero, h.1, h.2]
    · rw [if_neg h, if_neg h, zero_add]
  rw [Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun i' _ => hsplit x' i']
  rw [Finset.sum_congr rfl fun x' _ => Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'; rw [if_neg (fun h => hi' h.2)]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro x' _ hx'
    exact Finset.sum_eq_zero fun i' _ => if_neg (fun h => hx' h.1)
  · intro h; exact absurd (Finset.mem_univ x) h

lemma Q_G_comm (a : ℝ) (J : (Fin D → Fin L) → (Fin D → Fin L) → ℝ) (x : Fin D → Fin L) (i : Fin m) :
    Commute (pauliOp (ent35WordQ x i)) (Gop a J x i) := by
  unfold Gop
  refine Commute.sum_right _ _ _ fun x' _ => Commute.sum_right _ _ _ fun i' _ => ?_
  split_ifs
  · exact Commute.zero_right _
  · exact (Q_comm x x' i i').smul_right _

lemma R_G_comm (a : ℝ) (J : (Fin D → Fin L) → (Fin D → Fin L) → ℝ) (x : Fin D → Fin L)
    (i j : Fin m) (hij : i ≠ j) :
    Commute (pauliOp (wR x i j hij)) (Gop a J x i) := by
  unfold Gop
  refine Commute.sum_right _ _ _ fun x' _ => Commute.sum_right _ _ _ fun i' _ => ?_
  split_ifs with h
  · exact Commute.zero_right _
  · exact (R_comm x i j hij x' i' h).smul_right _

lemma trace_E_Q_Pc (hm : 2 ≤ m) (a : ℝ) (J : (Fin D → Fin L) → (Fin D → Fin L) → ℝ) (β : ℝ)
    (x : Fin D → Fin L) (i : Fin m) :
    (NormedSpace.exp (((-β : ℝ) : ℂ) • ham (ent35Coeff D L m a J)) *
        (pauliOp (ent35WordQ x i) * Pc)).trace =
      ((Real.tanh (β * (a + ∑ y, J x y)) : ℝ) : ℂ) *
        (NormedSpace.exp (((-β : ℝ) : ℂ) • ham (ent35Coeff D L m a J)) * Pc).trace := by
  set s : ℂ := ((-β : ℝ) : ℂ) with hs
  set E := NormedSpace.exp (s • ham (ent35Coeff D L m a J)) with hE
  set t : ℝ := β * (a + ∑ y, J x y) with ht
  have hE2 : E = NormedSpace.exp (s • Hp a J) * NormedSpace.exp (s • Kop J) := by
    rw [hE, H_split, smul_add]
    exact Matrix.exp_add_of_commute _ _ (((Hp_K_comm a J).smul_left s).smul_right s)
  have hEPc : E * Pc = NormedSpace.exp (s • Hp a J) * Pc := by
    rw [hE2, Matrix.mul_assoc, exp_mul_of_mul_eq_zero (s • Kop (m := m) J) Pc
      (by rw [Matrix.smul_mul, K_Pc, smul_zero])]
  obtain ⟨j, hij⟩ : ∃ j : Fin m, i ≠ j := by
    by_cases hi : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by rw [h] at hi; simp at hi⟩
    · exact ⟨⟨0, by omega⟩, fun h => by rw [h] at hi; simp at hi⟩
  set Q := pauliOp (ent35WordQ x i) with hQ
  set G := Gop a J x i with hG
  set R := pauliOp (wR x i j hij) with hR
  have hsplit : s • Hp a J = ((t : ℝ) : ℂ) • Q + s • G := by
    rw [Hp_eq a J x i, smul_add, smul_smul]
    congr 2
    rw [hs, ht]; push_cast; ring
  have hQQ : Q * Q = 1 := pauliOp_sq _
  have hexp : NormedSpace.exp (s • Hp a J) =
      (((Real.cosh t : ℝ) : ℂ) • (1 : Op (Ent35Qubit D L m)) + ((Real.sinh t : ℝ) : ℂ) • Q) *
        NormedSpace.exp (s • G) := by
    rw [hsplit, Matrix.exp_add_of_commute _ _ (((Q_G_comm a J x i).smul_left _).smul_right _),
      exp_smul_invol Q hQQ]
  set Y := NormedSpace.exp (s • G) * Pc with hY
  have hQY : (Q * Y).trace = 0 := by
    have hRY : Commute R Y :=
      (commute_exp ((R_G_comm a J x i j hij).smul_right s)).mul_right (R_Pc_comm x i j hij)
    have hRR : R * R = 1 := pauliOp_sq _
    have hRQ : R * Q = -(Q * R) := R_anticomm x i j hij
    have key : (Q * Y).trace = -(Q * Y).trace := by
      calc (Q * Y).trace = (R * (R * (Q * Y))).trace := by
            rw [← Matrix.mul_assoc R R (Q * Y), hRR, Matrix.one_mul]
        _ = (R * (Q * Y) * R).trace := Matrix.trace_mul_comm _ _
        _ = (R * Q * (Y * R)).trace := by simp only [Matrix.mul_assoc]
        _ = (R * Q * (R * Y)).trace := by rw [← hRY.eq]
        _ = (-(Q * R) * (R * Y)).trace := by rw [hRQ]
        _ = -(Q * Y).trace := by
            rw [neg_mul, Matrix.trace_neg, Matrix.mul_assoc, ← Matrix.mul_assoc R R Y, hRR,
              Matrix.one_mul]
    linear_combination key / 2
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have h1 : (E * (Q * Pc)).trace = ((Real.sinh t : ℝ) : ℂ) * Y.trace := by
    rw [show E * (Q * Pc) = E * Pc * Q by rw [(Q_Pc_comm x i).eq, Matrix.mul_assoc],
      Matrix.trace_mul_comm, hEPc, hexp, Matrix.mul_assoc, ← hY, Matrix.add_mul, Matrix.mul_add,
      Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.one_mul, hQY, ← Matrix.mul_assoc, hQQ,
      Matrix.one_mul, smul_zero, zero_add, smul_eq_mul]
  have h2 : (E * Pc).trace = ((Real.cosh t : ℝ) : ℂ) * Y.trace := by
    rw [hEPc, hexp, Matrix.mul_assoc, ← hY, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, Matrix.one_mul, hQY, smul_zero,
      add_zero, smul_eq_mul]
  have hc' : ((Real.cosh t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc
  rw [h1, h2, Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div]
  field_simp

end Main2

end T35

namespace T35

section Final2

variable {D L m : ℕ}

lemma ham_herm (c : PauliWord (Ent35Qubit D L m) → ℝ) : (ham c)ᴴ = ham c := by
  unfold ham
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Matrix.conjTranspose_smul, pauliOp_herm]
  simp

lemma pos_parts (a : ℝ) (J : (Fin D → Fin L) → (Fin D → Fin L) → ℝ) (β : ℝ) :
    (NormedSpace.exp (((-β : ℝ) : ℂ) • ham (ent35Coeff D L m a J))).trace.im = 0 ∧
    0 < (NormedSpace.exp (((-β : ℝ) : ℂ) • ham (ent35Coeff D L m a J))).trace.re ∧
    0 < (NormedSpace.exp (((-β : ℝ) : ℂ) • ham (ent35Coeff D L m a J)) * Pc).trace.re := by
  set H := ham (ent35Coeff D L m a J) with hH
  set F := NormedSpace.exp (((-β / 2 : ℝ) : ℂ) • H) with hF
  have hFF : NormedSpace.exp (((-β : ℝ) : ℂ) • H) = F * F := by
    rw [hF, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    congr 2; push_cast; ring
  have hFH : Fᴴ = F := by
    rw [hF, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH, ham_herm]
    simp
  have hinv := exp_mul_exp_neg (((-β / 2 : ℝ) : ℂ) • H)
  have hF0 : F ≠ 0 := by
    intro h; rw [← hF, h, Matrix.zero_mul] at hinv
    exact absurd hinv.symm one_ne_zero
  have hPF0 : Pc * F ≠ 0 := by
    intro h
    apply Pc_ne_zero (D := D) (L := L) (m := m)
    rw [← Matrix.mul_one Pc, ← hinv, ← hF, ← Matrix.mul_assoc, h, Matrix.zero_mul]
  have hPcH : (Pc (D := D) (L := L) (m := m))ᴴ = Pc := Pc_psd.isHermitian.eq
  refine ⟨?_, ?_, ?_⟩
  · rw [hFF]; exact trace_mul_im hFH hFH
  · rw [hFF, ← congrArg (· * F) hFH]
    exact re_trace_conjTranspose_mul_self_pos F hF0
  · have e : (Pc * F)ᴴ * (Pc * F) = F * Pc * F := by
      rw [Matrix.conjTranspose_mul, hFH, hPcH, Matrix.mul_assoc, ← Matrix.mul_assoc Pc Pc F, Pc_sq,
        ← Matrix.mul_assoc]
    have e2 : (F * F * Pc).trace = ((Pc * F)ᴴ * (Pc * F)).trace := by
      rw [e, Matrix.trace_mul_cycle F Pc F]
    rw [hFF, e2]
    exact re_trace_conjTranspose_mul_self_pos _ hPF0

end Final2

end T35

open T35 in
theorem solution (D L m : ℕ) (hm : 2 ≤ m) (a : ℝ) (ha : 0 ≤ a)
    (J : (Fin D → Fin L) → (Fin D → Fin L) → ℝ) (hJsymm : ∀ x y, J x y = J y x)
    (hJnn : ∀ x y, 0 ≤ J x y) :
    IsCommutingPauli (ent35Coeff D L m a J) ∧
    (∀ P, ent35Coeff D L m a J P ≠ 0 → (pauliSupport P).card ≤ 2 * m - 1) ∧
    ∀ β : ℝ, (∃ x, 1 < (m : ℝ) * Real.tanh (β * (a + ∑ y, J x y))) →
      ¬ IsSeparable (gibbs (ham (ent35Coeff D L m a J)) β) := by
  refine ⟨op_commute a J, op_support hm a J, ?_⟩
  rintro β ⟨x, hx⟩ hsep
  have hb := separable_bound x _ hsep
  obtain ⟨him, hre, hPc⟩ := pos_parts (m := m) a J β
  set E := NormedSpace.exp (((-β : ℝ) : ℂ) • ham (ent35Coeff D L m a J)) with hE
  have hg : gibbs (ham (ent35Coeff D L m a J)) β = (E.trace)⁻¹ • E := rfl
  have hW : (E * (∑ i : Fin m, pauliOp (ent35WordQ x i) * Pc - Pc)).trace =
      ((((m : ℝ) * Real.tanh (β * (a + ∑ y, J x y)) - 1 : ℝ)) : ℂ) * (E * Pc).trace := by
    rw [Matrix.mul_sub, Finset.mul_sum, Matrix.trace_sub, Matrix.trace_sum]
    simp only [hE, trace_E_Q_Pc hm a J β x]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hg, Matrix.smul_mul, Matrix.trace_smul, hW] at hb
  have hEt : E.trace = ((E.trace.re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
  rw [hEt, smul_eq_mul, ← Complex.ofReal_inv, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul] at hb
  have h1 : 0 < (E.trace.re)⁻¹ * ((m : ℝ) * Real.tanh (β * (a + ∑ y, J x y)) - 1) :=
    mul_pos (inv_pos.mpr hre) (by linarith)
  have h2 := mul_pos h1 hPc
  linarith
