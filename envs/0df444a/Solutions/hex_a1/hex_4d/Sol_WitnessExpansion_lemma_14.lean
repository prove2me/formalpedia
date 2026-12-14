-- Prove2me | solution 1 for WitnessExpansion.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T19:49:17.575797+00:00
-- url     : https://prove2.me/submissions/e79df385-0a9e-46cc-bc5b-9eb558d2f31a

import Mathlib
import Definitions.hex_1d.hex_33.Def_WitnessExpansion_Fermion

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section
namespace WitnessExpansion

open FermiCap.Gaussian

theorem ps_mul {n : ℕ} (σ τ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    pauliString σ * pauliString τ = pauliString (fun k => σ k * τ k) := by
  ext x z
  simp only [Matrix.mul_apply, pauliString]
  rw [show (∑ y : Qubits n, (∏ k, σ k (x k) (y k)) * ∏ k, τ k (y k) (z k)) =
      ∑ y : Qubits n, ∏ k, (σ k (x k) (y k) * τ k (y k) (z k)) from
    Finset.sum_congr rfl (fun y _ => (Finset.prod_mul_distrib).symm)]
  have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin 2)))
    (fun k j => σ k (x k) j * τ k j (z k))
  rw [Fintype.piFinset_univ] at this
  rw [← this]

theorem ps_star {n : ℕ} (σ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    star (pauliString σ) = pauliString (fun k => star (σ k)) := by
  ext x y
  simp only [pauliString, Matrix.star_apply]
  exact map_prod (starRingEnd ℂ) _ _

theorem ps_one {n : ℕ} : pauliString (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  simp only [pauliString, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · have : ∃ k, x k ≠ y k := by
      by_contra hc; push Not at hc; exact h (funext hc)
    obtain ⟨k, hk⟩ := this
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

theorem ps_neg_of {n : ℕ} (σ τ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (a : Fin n)
    (h1 : ∀ k, k ≠ a → σ k = τ k) (h2 : σ a = -τ a) : pauliString σ = - pauliString τ := by
  ext x y
  simp only [pauliString, Matrix.neg_apply]
  rw [← Finset.mul_prod_erase Finset.univ (fun k => σ k (x k) (y k)) (Finset.mem_univ a),
    ← Finset.mul_prod_erase Finset.univ (fun k => τ k (x k) (y k)) (Finset.mem_univ a)]
  have : ∏ k ∈ Finset.univ.erase a, σ k (x k) (y k) = ∏ k ∈ Finset.univ.erase a, τ k (x k) (y k) := by
    refine Finset.prod_congr rfl (fun k hk => ?_)
    have : k ≠ a := Finset.ne_of_mem_erase hk
    rw [h1 k this]
  rw [this, h2]
  simp

theorem ps_anticomm {n : ℕ} (σ τ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (a : Fin n)
    (h1 : ∀ k, k ≠ a → σ k * τ k = τ k * σ k) (h2 : σ a * τ a = -(τ a * σ a)) :
    pauliString σ * pauliString τ = - (pauliString τ * pauliString σ) := by
  rw [ps_mul, ps_mul]
  exact ps_neg_of _ _ a h1 h2

theorem ps_comm {n : ℕ} (σ τ : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (h1 : ∀ k, σ k * τ k = τ k * σ k) :
    pauliString σ * pauliString τ = pauliString τ * pauliString σ := by
  rw [ps_mul, ps_mul]
  congr 1
  funext k
  exact h1 k

-- 2x2 facts
theorem XZ : pauliX * pauliZ = -(pauliZ * pauliX) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
theorem YZ : pauliY * pauliZ = -(pauliZ * pauliY) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
theorem XY : pauliX * pauliY = -(pauliY * pauliX) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, Matrix.mul_apply, Fin.sum_univ_two]
theorem XX : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
theorem YY : pauliY * pauliY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]
theorem ZZ : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
theorem Xs : star pauliX = pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]
theorem Ys : star pauliY = pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY]
theorem Zs : star pauliZ = pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]


def sig {n : ℕ} (p : Fin (2 * n)) (k : Fin n) : Matrix (Fin 2) (Fin 2) ℂ :=
  if k.val < p.val / 2 then pauliZ
  else if k.val = p.val / 2 then (if p.val % 2 = 0 then pauliX else pauliY)
  else 1

theorem maj_eq {n : ℕ} (p : Fin (2 * n)) : majorana n p = pauliString (sig p) := rfl

theorem maj_star {n : ℕ} (p : Fin (2 * n)) : star (majorana n p) = majorana n p := by
  rw [maj_eq, ps_star]
  congr 1
  funext k
  unfold sig
  split_ifs <;> simp [Xs, Ys, Zs]

theorem maj_sq {n : ℕ} (p : Fin (2 * n)) : majorana n p * majorana n p = 1 := by
  rw [maj_eq, ps_mul, ← ps_one]
  congr 1
  funext k
  unfold sig
  split_ifs <;> simp [XX, YY, ZZ]

theorem comm_one (A : Matrix (Fin 2) (Fin 2) ℂ) : A * 1 = 1 * A := by simp

theorem sig_lt {n : ℕ} (p q : Fin (2 * n)) (h : p.val / 2 < q.val / 2) :
    majorana n p * majorana n q = -(majorana n q * majorana n p) := by
  rw [maj_eq, maj_eq]
  refine ps_anticomm _ _ ⟨p.val / 2, by omega⟩ ?_ ?_
  · intro k hk
    have hk' : k.val ≠ p.val / 2 := fun h' => hk (Fin.ext h')
    unfold sig
    split_ifs <;> first | omega | simp [ZZ] | (simp; done) | skip
  · unfold sig
    simp only [Nat.lt_irrefl, if_false, if_true, h]
    split_ifs <;> simp [XZ, YZ]


theorem maj_anti {n : ℕ} (p q : Fin (2 * n)) (hpq : p ≠ q) :
    majorana n p * majorana n q = -(majorana n q * majorana n p) := by
  rcases lt_trichotomy (p.val / 2) (q.val / 2) with h | h | h
  · exact sig_lt p q h
  · rw [maj_eq, maj_eq]
    have hpar : p.val % 2 ≠ q.val % 2 := by
      intro h2; apply hpq; apply Fin.ext; omega
    refine ps_anticomm _ _ ⟨p.val / 2, by omega⟩ ?_ ?_
    · intro k hk
      have hk' : k.val ≠ p.val / 2 := fun h' => hk (Fin.ext h')
      unfold sig
      rw [← h]
      split_ifs <;> simp
    · unfold sig
      rw [← h]
      simp only [Nat.lt_irrefl, if_false, if_true]
      by_cases h0 : p.val % 2 = 0
      · have : q.val % 2 ≠ 0 := by omega
        simp [h0, this, XY]
      · have : q.val % 2 = 0 := by omega
        simp [h0, this]
        rw [XY, neg_neg]
  · have := sig_lt q p h
    rw [this]; simp


theorem par_eq (n : ℕ) : parity n = pauliString (fun _ : Fin n => pauliZ) := rfl

theorem par_star (n : ℕ) : star (parity n) = parity n := by
  rw [par_eq, ps_star]; simp [Zs]

theorem par_sq (n : ℕ) : parity n * parity n = 1 := by
  rw [par_eq, ps_mul, ← ps_one]; congr 1; funext k; simp [ZZ]

theorem maj_par {n : ℕ} (p : Fin (2 * n)) :
    majorana n p * parity n = -(parity n * majorana n p) := by
  rw [maj_eq, par_eq]
  refine ps_anticomm _ _ ⟨p.val / 2, by omega⟩ ?_ ?_
  · intro k hk
    have hk' : k.val ≠ p.val / 2 := fun h' => hk (Fin.ext h')
    unfold sig
    split_ifs <;> first | omega | simp [ZZ] | skip
  · unfold sig
    simp only [Nat.lt_irrefl, if_false, if_true]
    split_ifs <;> simp [XZ, YZ]

def TT {n : ℕ} (l : List (Fin (2 * n))) : Op n := (l.map (majorana n)).prod

theorem TT_nil {n : ℕ} : TT (n := n) [] = 1 := rfl
theorem TT_cons {n : ℕ} (a : Fin (2 * n)) (l : List (Fin (2 * n))) :
    TT (a :: l) = majorana n a * TT l := by simp [TT]

theorem TT_comm1 {n : ℕ} (j : Fin (2 * n)) (l : List (Fin (2 * n))) (hl : l.Nodup) :
    majorana n j * TT l = ((-1 : ℂ) ^ (l.length + if j ∈ l then 1 else 0)) • (TT l * majorana n j) := by
  induction l with
  | nil => simp [TT_nil]
  | cons a l ih =>
    have hl' := List.nodup_cons.mp hl
    rw [TT_cons]
    by_cases hja : j = a
    · subst hja
      have hj : j ∉ l := hl'.1
      have this := ih hl'.2
      rw [if_neg hj, add_zero] at this
      have e1 : majorana n j * (majorana n j * TT l) = TT l := by rw [← mul_assoc, maj_sq, one_mul]
      simp only [List.length_cons, List.mem_cons, true_or, if_true]
      have e2 : majorana n j * TT l * majorana n j = (-1 : ℂ) ^ l.length • TT l := by
        rw [this, Matrix.smul_mul, mul_assoc, maj_sq, mul_one]
      rw [e1, e2, smul_smul, ← pow_add]
      have : Even (l.length + 1 + 1 + l.length) := ⟨l.length + 1, by ring⟩
      rw [this.neg_one_pow, one_smul]
    · have hj : (j ∈ a :: l) ↔ j ∈ l := by simp [hja]
      have this := ih hl'.2
      have hc := maj_anti j a hja
      simp only [List.length_cons, hj]
      have hp : ∀ b : ℕ, (-1 : ℂ) ^ (l.length + 1 + b) = -(-1) ^ (l.length + b) := by
        intro b; rw [add_right_comm, pow_succ]; ring
      rw [← mul_assoc, hc, Matrix.neg_mul, mul_assoc, this, Matrix.mul_smul, hp, neg_smul, Matrix.mul_assoc]

theorem TT_par {n : ℕ} (l : List (Fin (2 * n))) :
    parity n * TT l = ((-1 : ℂ) ^ l.length) • (TT l * parity n) := by
  induction l with
  | nil => simp [TT_nil]
  | cons a l ih =>
    rw [TT_cons]
    have h := maj_par a
    have h' : parity n * majorana n a = -(majorana n a * parity n) := by rw [h]; simp
    rw [← mul_assoc, h', Matrix.neg_mul, mul_assoc, ih, Matrix.mul_smul, List.length_cons, pow_succ,
      mul_neg_one, neg_smul, Matrix.mul_assoc]


theorem TT_comm2 {n : ℕ} (l₁ l₂ : List (Fin (2 * n))) (h2 : l₂.Nodup) :
    TT l₁ * TT l₂ = ((-1 : ℂ) ^ (l₁.length * l₂.length + (l₁.filter (fun x => decide (x ∈ l₂))).length)) •
      (TT l₂ * TT l₁) := by
  induction l₁ with
  | nil => simp [TT_nil]
  | cons a l ih =>
    rw [TT_cons, mul_assoc, ih, Matrix.mul_smul, ← mul_assoc, TT_comm1 a l₂ h2, Matrix.smul_mul,
      smul_smul, Matrix.mul_assoc]
    congr 1
    rw [← pow_add]
    congr 1
    simp only [List.length_cons, List.filter_cons]
    by_cases hx : a ∈ l₂ <;> simp [hx] <;> ring


theorem TT_unit {n : ℕ} (l : List (Fin (2 * n))) : TT l * star (TT l) = 1 := by
  induction l with
  | nil => simp [TT_nil]
  | cons a l ih =>
    rw [TT_cons, star_mul, maj_star, mul_assoc, ← mul_assoc (TT l), ih, one_mul, maj_sq]

theorem TT_star {n : ℕ} (l : List (Fin (2 * n))) (hl : l.Nodup) :
    star (TT l) = ((-1 : ℂ) ^ (l.length.choose 2)) • TT l := by
  induction l with
  | nil => simp [TT_nil]
  | cons a l ih =>
    have hl' := List.nodup_cons.mp hl
    have ih := ih hl'.2
    have hc := TT_comm1 a l hl'.2
    rw [if_neg hl'.1, add_zero] at hc
    have hc2 : TT l * majorana n a = (-1 : ℂ) ^ l.length • (majorana n a * TT l) := by
      rw [hc, smul_smul, ← pow_add, ← two_mul, pow_mul]; simp
    rw [TT_cons, star_mul, maj_star, ih, Matrix.smul_mul, hc2, smul_smul, ← pow_add, List.length_cons]
    congr 2
    have := Nat.choose_succ_succ' l.length 1
    rw [Nat.choose_one_right] at this
    show _ = (l.length + 1).choose (1 + 1)
    rw [this]; ring


theorem mp_eq {n : ℕ} (S : Finset (Fin (2 * n))) : majProd n S = TT (S.sort (· ≤ ·)) := rfl

theorem sort_filter_len {n : ℕ} (R S : Finset (Fin (2 * n))) :
    ((R.sort (· ≤ ·)).filter (fun x => decide (x ∈ S.sort (· ≤ ·)))).length = (R ∩ S).card := by
  have h1 : (fun x => decide (x ∈ S.sort (· ≤ ·))) = (fun x => decide (x ∈ S)) := by
    funext x; simp
  rw [h1]
  have hnd : ((R.sort (· ≤ ·)).filter (fun x => decide (x ∈ S))).Nodup :=
    (Finset.sort_nodup _ _).filter _
  rw [← List.toFinset_card_of_nodup hnd, List.toFinset_filter, Finset.sort_toFinset]
  congr 1
  ext x; simp [Finset.mem_inter, and_comm]

theorem mp_comm {n : ℕ} (R S : Finset (Fin (2 * n))) :
    majProd n R * majProd n S =
      ((-1 : ℂ) ^ (R.card * S.card + (R ∩ S).card)) • (majProd n S * majProd n R) := by
  rw [mp_eq, mp_eq, TT_comm2 _ _ (Finset.sort_nodup _ _), sort_filter_len]
  simp [Finset.length_sort]

theorem mp_unit {n : ℕ} (S : Finset (Fin (2 * n))) : majProd n S * star (majProd n S) = 1 :=
  TT_unit _

theorem mp_star {n : ℕ} (S : Finset (Fin (2 * n))) :
    star (majProd n S) = ((-1 : ℂ) ^ (S.card.choose 2)) • majProd n S := by
  rw [mp_eq, TT_star _ (Finset.sort_nodup _ _)]
  simp [Finset.length_sort]

theorem mp_par {n : ℕ} (S : Finset (Fin (2 * n))) :
    parity n * majProd n S = ((-1 : ℂ) ^ S.card) • (majProd n S * parity n) := by
  rw [mp_eq, TT_par]
  simp [Finset.length_sort]

theorem mp_conj {n : ℕ} (R S : Finset (Fin (2 * n))) :
    majProd n R * majProd n S * star (majProd n R) =
      ((-1 : ℂ) ^ (R.card * S.card + (R ∩ S).card)) • majProd n S := by
  rw [mp_comm, Matrix.smul_mul, mul_assoc, mp_unit, mul_one]


theorem trace_proj {D : Type} [Fintype D] [DecidableEq D] (A : Matrix D D ℂ) (v : D → ℂ) :
    (A * proj v).trace = star v ⬝ᵥ (A *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, proj, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  ring

def vv {n : ℕ} (v : Qubits n → ℂ) : Qubits n × Qubits n → ℂ := fun p => v p.1 * v p.2

theorem kron_quad {n : ℕ} (v : Qubits n → ℂ) (A B : Op n) :
    star (vv v) ⬝ᵥ ((A ⊗ₖ B) *ᵥ vv v) = (star v ⬝ᵥ (A *ᵥ v)) * (star v ⬝ᵥ (B *ᵥ v)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, vv,
    Pi.star_apply, star_mul']
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
  ring


abbrev Op2 (n : ℕ) := Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ

def gg {n : ℕ} (j : Fin (2 * n)) : Op2 n := majorana n j ⊗ₖ majorana n j

theorem gg_sq {n : ℕ} (j : Fin (2 * n)) : gg j * gg j = 1 := by
  unfold gg
  rw [← Matrix.mul_kronecker_mul, maj_sq]
  exact Matrix.one_kronecker_one

theorem gg_star {n : ℕ} (j : Fin (2 * n)) : star (gg j) = gg j := by
  unfold gg
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, ← Matrix.star_eq_conjTranspose,
    maj_star]

theorem gg_comm {n : ℕ} (j k : Fin (2 * n)) : gg j * gg k = gg k * gg j := by
  by_cases h : j = k
  · rw [h]
  · unfold gg
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, maj_anti j k h]
    have hn : ∀ X : Op n, -X = (-1 : ℂ) • X := fun X => (neg_one_smul ℂ X).symm
    simp only [hn, smul_kronecker, kronecker_smul, smul_smul]
    norm_num

def FF {n : ℕ} (l : List (Fin (2 * n))) : Op2 n := (l.map (fun j => 1 + gg j)).prod

theorem FF_cons {n : ℕ} (a : Fin (2 * n)) (l : List (Fin (2 * n))) :
    FF (a :: l) = (1 + gg a) * FF l := by simp [FF]

theorem FF_comm {n : ℕ} (a : Fin (2 * n)) (l : List (Fin (2 * n))) :
    Commute (1 + gg a) (FF l) := by
  unfold FF
  apply Commute.list_prod_right
  intro b hb
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
  unfold Commute SemiconjBy
  simp only [mul_add, add_mul, mul_one, one_mul]
  rw [gg_comm a j]
  abel

theorem FF_star {n : ℕ} (l : List (Fin (2 * n))) : star (FF l) = FF l := by
  induction l with
  | nil => simp [FF]
  | cons a l ih =>
    rw [FF_cons, star_mul, ih, star_add, star_one, gg_star]
    exact ((FF_comm a l).eq).symm

theorem FF_sq {n : ℕ} (l : List (Fin (2 * n))) :
    FF l * FF l = ((2 : ℂ) ^ l.length) • FF l := by
  induction l with
  | nil => simp [FF]
  | cons a l ih =>
    rw [FF_cons, List.length_cons]
    have hc := (FF_comm a l).eq
    calc (1 + gg a) * FF l * ((1 + gg a) * FF l)
        = (1 + gg a) * (FF l * (1 + gg a)) * FF l := by simp only [mul_assoc]
      _ = (1 + gg a) * ((1 + gg a) * FF l) * FF l := by rw [hc]
      _ = ((1 + gg a) * (1 + gg a)) * (FF l * FF l) := by simp only [mul_assoc]
      _ = _ := by
        rw [ih, show (1 + gg a) * (1 + gg a) = (2 : ℂ) • (1 + gg a) by
          simp only [mul_add, add_mul, mul_one, one_mul, gg_sq]
          rw [two_smul]
          abel]
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_succ]


theorem TT_kron {n : ℕ} (l : List (Fin (2 * n))) :
    TT l ⊗ₖ TT l = (l.map gg).prod := by
  induction l with
  | nil => simp [TT_nil, Matrix.one_kronecker_one]
  | cons a l ih =>
    rw [TT_cons, Matrix.mul_kronecker_mul, ih]
    simp [gg]

theorem Q_eq {n : ℕ} (T : Finset (Fin (2 * n))) :
    ∑ S ∈ T.powerset, (majProd n S ⊗ₖ majProd n S) = FF (T.sort (· ≤ ·)) := by
  induction T using Finset.induction_on_min with
  | empty => simp [FF, majProd, Matrix.one_kronecker_one]
  | insert a T hlt ih =>
    have haT : a ∉ T := fun h => lt_irrefl _ (hlt a h)
    rw [Finset.sum_powerset_insert haT, ih,
      Finset.sort_insert (· ≤ ·) (fun b hb => (hlt b hb).le) haT, FF_cons]
    have : ∀ S ∈ T.powerset, majProd n (insert a S) ⊗ₖ majProd n (insert a S)
        = gg a * (majProd n S ⊗ₖ majProd n S) := by
      intro S hS
      have hS' : S ⊆ T := Finset.mem_powerset.mp hS
      have haS : a ∉ S := fun h => haT (hS' h)
      rw [mp_eq, mp_eq, Finset.sort_insert (· ≤ ·) (fun b hb => (hlt b (hS' hb)).le) haS, TT_cons]
      unfold gg
      rw [Matrix.mul_kronecker_mul]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, ih, add_mul, one_mul]
    try abel


open scoped MatrixOrder in
theorem quad_nonneg {D : Type} [Fintype D] [DecidableEq D] (F A : Matrix D D ℂ) (c : ℝ) (hc : 0 < c)
    (hs : star F = F) (hF : F * F = (c : ℂ) • F) (x : D → ℂ) :
    0 ≤ star x ⬝ᵥ ((A * F * star A) *ᵥ x) := by
  set X := F * star A with hX
  have hXX : star X * X = (c : ℂ) • (A * F * star A) := by
    rw [hX, star_mul, star_star, hs]
    calc A * F * (F * star A) = A * (F * F) * star A := by simp only [mul_assoc]
      _ = _ := by rw [hF, Matrix.mul_smul, Matrix.smul_mul]
  have hM : A * F * star A = ((c : ℂ)⁻¹) • (star X * X) := by
    rw [hXX, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hc.ne'), one_smul]
  rw [hM, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h1 := (Matrix.posSemidef_conjTranspose_mul_self X).dotProduct_mulVec_nonneg x
  have h2 : (0 : ℂ) ≤ (c : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]; exact Complex.zero_le_real.mpr (inv_nonneg.mpr hc.le)
  exact mul_nonneg h2 h1


open Polynomial in
theorem coeff_one_sub_pow (t i : ℕ) :
    (((1 : ℤ[X]) - X) ^ t).coeff i = (-1) ^ i * (t.choose i : ℤ) := by
  have h : ((1 : ℤ[X]) - X) ^ t = ∑ m ∈ Finset.range (t + 1), C ((-1) ^ m * (t.choose m : ℤ)) * X ^ m := by
    rw [sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [one_pow, mul_one, neg_pow, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [h, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases hi : i ∈ Finset.range (t + 1)
  · rw [if_pos hi]
  · rw [if_neg hi]
    have : t < i := by simpa using hi
    simp [Nat.choose_eq_zero_of_lt this]


open Polynomial in
theorem sign_sum (n r : ℕ) (S : Finset (Fin (2 * n))) :
    ∑ R ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard r, ((-1 : ℤ) ^ (R ∩ S).card)
      = kraw r S.card n := by
  classical
  set P : ℤ[X] := ∏ j : Fin (2 * n), (1 + C (if j ∈ S then (-1 : ℤ) else 1) * X) with hP
  have ha : P = ∑ R ∈ (Finset.univ : Finset (Fin (2 * n))).powerset,
      C ((-1 : ℤ) ^ (R ∩ S).card) * X ^ R.card := by
    rw [hP]
    rw [Finset.prod_one_add (s := (Finset.univ : Finset (Fin (2 * n))))
      (f := fun j => C (if j ∈ S then (-1 : ℤ) else 1) * X)]
    refine Finset.sum_congr rfl (fun R _ => ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod]
    congr 2
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, Finset.filter_mem_eq_inter]
  have hb : P = (1 - X) ^ S.card * (1 + X) ^ (2 * n - S.card) := by
    rw [hP]
    have : ∀ j : Fin (2 * n), (1 + C (if j ∈ S then (-1 : ℤ) else 1) * X : ℤ[X]) =
        if j ∈ S then (1 - X) else (1 + X) := by
      intro j; by_cases h : j ∈ S <;> simp [h, sub_eq_add_neg]
    simp only [this]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.univ.filter (fun j : Fin (2 * n) => j ∈ S)).card = S.card := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * n))))
      (fun j => j ∈ S)
    rw [h1, Finset.card_univ, Fintype.card_fin] at h2
    rw [h1, show (Finset.univ.filter (fun j : Fin (2 * n) => ¬ j ∈ S)).card = 2 * n - S.card by omega]
  have hc := congrArg (fun p : ℤ[X] => p.coeff r) (ha.symm.trans hb)
  rw [Polynomial.finsetSum_coeff] at hc
  simp only [Polynomial.coeff_C_mul_X_pow] at hc
  rw [← Finset.sum_filter] at hc
  have hf : ((Finset.univ : Finset (Fin (2 * n))).powerset.filter (fun a => r = a.card)) =
      (Finset.univ : Finset (Fin (2 * n))).powersetCard r := by
    rw [Finset.powersetCard_eq_filter]; ext a; simp [eq_comm]
  rw [hf] at hc
  rw [hc, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold kraw
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only
  rw [coeff_one_sub_pow, Polynomial.coeff_one_add_X_pow]


theorem proj_mulVec {D : Type} [Fintype D] [DecidableEq D] (v w : D → ℂ) :
    proj v *ᵥ w = (star v ⬝ᵥ w) • v := by
  simp [proj, Matrix.vecMulVec_mulVec]

theorem odd_zero {n : ℕ} (v : Qubits n → ℂ) (hv : star v ⬝ᵥ v = 1)
    (hP : proj v * parity n = parity n * proj v) (S : Finset (Fin (2 * n))) (hS : Odd S.card) :
    star v ⬝ᵥ (majProd n S *ᵥ v) = 0 := by
  set μ : ℂ := star v ⬝ᵥ (parity n *ᵥ v) with hμ
  have h1 : parity n *ᵥ v = μ • v := by
    have h := congrArg (fun M => M *ᵥ v) hP
    simp only [← Matrix.mulVec_mulVec, proj_mulVec, hv, one_smul] at h
    exact h.symm
  have hPP : parity n *ᵥ (parity n *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, par_sq, Matrix.one_mulVec]
  have hμ2 : μ * μ = 1 := by
    rw [h1, Matrix.mulVec_smul, h1, smul_smul] at hPP
    have := congrArg (fun w => star v ⬝ᵥ w) hPP
    simp only [dotProduct_smul, hv, smul_eq_mul, mul_one] at this
    exact this
  have hst : star μ = μ := by
    rcases mul_self_eq_one_iff.mp hμ2 with h | h <;> simp [h]
  set t : ℂ := star v ⬝ᵥ (majProd n S *ᵥ v) with ht
  have hA1 : star v ⬝ᵥ (parity n *ᵥ (majProd n S *ᵥ v)) = μ * t := by
    rw [Matrix.dotProduct_mulVec]
    have : star v ᵥ* parity n = star (parity n *ᵥ v) := by
      rw [Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, par_star]
    rw [this, h1, star_smul, smul_dotProduct, hst, smul_eq_mul]
  have hA2 : star v ⬝ᵥ (parity n *ᵥ (majProd n S *ᵥ v)) = -(μ * t) := by
    rw [Matrix.mulVec_mulVec, mp_par, hS.neg_one_pow, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h1,
      Matrix.mulVec_smul]
    simp [dotProduct_smul, ht]
  have : μ * t = 0 := by
    have := hA1.symm.trans hA2
    linear_combination (1/2 : ℂ) * this
  rcases mul_eq_zero.mp this with h | h
  · rw [h] at hμ2; simp at hμ2
  · exact h


theorem proj_star {D : Type} [Fintype D] [DecidableEq D] (v : D → ℂ) : star (proj v) = proj v := by
  ext i j
  simp [proj, Matrix.vecMulVec_apply, mul_comm]

theorem t_conj {n : ℕ} (v : Qubits n → ℂ) (S : Finset (Fin (2 * n))) :
    star (star v ⬝ᵥ (majProd n S *ᵥ v)) =
      (-1 : ℂ) ^ (S.card.choose 2) * (star v ⬝ᵥ (majProd n S *ᵥ v)) := by
  rw [← trace_proj, ← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, star_mul, proj_star,
    mp_star, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_mul_comm, smul_eq_mul]

theorem neg_one_pow_choose (ℓ : ℕ) : (-1 : ℂ) ^ ((2 * ℓ).choose 2) = (-1) ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have : (2 * (ℓ + 1)).choose 2 = (2 * ℓ).choose 2 + (4 * ℓ + 1) := by
      rw [show 2 * (ℓ + 1) = (2 * ℓ + 1) + 1 by ring, Nat.choose_succ_succ' (2 * ℓ + 1) 1,
        Nat.choose_succ_succ' (2 * ℓ) 1]
      simp only [Nat.choose_one_right]
      ring
    rw [this, pow_add, ih, pow_succ (-1 : ℂ) (4 * ℓ), pow_mul]
    norm_num
    ring

theorem re_sq {n : ℕ} (v : Qubits n → ℂ) (S : Finset (Fin (2 * n))) (ℓ : ℕ) (hS : S.card = 2 * ℓ) :
    ((((majHerm n S * proj v).trace.re) ^ 2 : ℝ) : ℂ) =
      (-1 : ℂ) ^ ℓ * (star v ⬝ᵥ (majProd n S *ᵥ v)) ^ 2 := by
  set t := star v ⬝ᵥ (majProd n S *ᵥ v) with ht
  set m := S.card.choose 2 with hm
  have htr : (majHerm n S * proj v).trace = (-Complex.I) ^ (S.card * (S.card - 1) / 2) * t := by
    unfold majHerm
    rw [Matrix.smul_mul, Matrix.trace_smul, trace_proj, smul_eq_mul]
  rw [← Nat.choose_two_right] at htr
  rw [htr]
  have htc : star t = (-1 : ℂ) ^ m * t := t_conj v S
  set u := (-Complex.I) ^ m * t with hu
  have hconj : star u = u := by
    have h1 : star ((-Complex.I) ^ m) = Complex.I ^ m := by
      rw [star_pow, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
    rw [hu, star_mul, htc, h1, neg_pow Complex.I m]
    ring
  have hre : ((u.re : ℝ) : ℂ) = u := Complex.conj_eq_iff_re.mp hconj
  rw [Complex.ofReal_pow, hre, hu, mul_pow, ← pow_mul, mul_comm m 2, pow_mul, neg_sq, Complex.I_sq,
    show m = (2 * ℓ).choose 2 from by rw [hm, hS], neg_one_pow_choose]


theorem qR_eq {n : ℕ} (v : Qubits n → ℂ) (R : Finset (Fin (2 * n))) :
    star (vv v) ⬝ᵥ ((((majProd n R ⊗ₖ (1 : Op n)) *
        (∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powerset, (majProd n S ⊗ₖ majProd n S))) *
        star (majProd n R ⊗ₖ (1 : Op n))) *ᵥ vv v) =
      ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powerset,
        (-1 : ℂ) ^ (R.card * S.card + (R ∩ S).card) * (star v ⬝ᵥ (majProd n S *ᵥ v)) ^ 2 := by
  rw [Finset.mul_sum, Finset.sum_mul, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  have e : (majProd n R ⊗ₖ (1 : Op n)) * (majProd n S ⊗ₖ majProd n S) * star (majProd n R ⊗ₖ (1 : Op n))
      = ((-1 : ℂ) ^ (R.card * S.card + (R ∩ S).card)) • (majProd n S ⊗ₖ majProd n S) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose,
      mp_conj, one_mul, mul_one, smul_kronecker]
  rw [e, Matrix.smul_mulVec, dotProduct_smul, kron_quad, smul_eq_mul, pow_two]

theorem sum_by_card {α : Type} [DecidableEq α] {M : Type} [AddCommMonoid M] (s : Finset α)
    (f : Finset α → M) :
    ∑ S ∈ s.powerset, f S = ∑ k ∈ Finset.range (s.card + 1), ∑ S ∈ s.powersetCard k, f S := by
  rw [Finset.powerset_card_disjiUnion]
  exact Finset.sum_disjiUnion _ _ _

theorem even_reduce (h : ℕ → ℂ) (hodd : ∀ k, Odd k → h k = 0) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N + 1), h k = ∑ ℓ ∈ Finset.range (N + 1), h (2 * ℓ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ _ (N + 1), hodd (2 * N + 1) ⟨N, rfl⟩]
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring]
    ring


end WitnessExpansion

open WitnessExpansion FermiCap.Gaussian

theorem solution (n : ℕ) (hn : 4 ≤ n) (ψ : FermiCap.Gaussian.Op n)
    (hψ : WitnessExpansion.IsFixedParityPure n ψ) (r : ℕ)
    (hr : r ≤ 2 * n) : 0 ≤ WitnessExpansion.sFun n r ψ := by
  obtain ⟨⟨v, hv, rfl⟩, hP⟩ := hψ
  set t : Finset (Fin (2 * n)) → ℂ := fun S => star v ⬝ᵥ (majProd n S *ᵥ v) with htdef
  have hodd : ∀ S : Finset (Fin (2 * n)), Odd S.card → t S = 0 := fun S hS => odd_zero v hv hP S hS
  -- the Gaussian-type form
  obtain ⟨Q, hQ⟩ : ∃ Q : Op2 n, Q = ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powerset, (majProd n S ⊗ₖ majProd n S) := ⟨_, rfl⟩
  have hQF : Q = FF ((Finset.univ : Finset (Fin (2 * n))).sort (· ≤ ·)) := by rw [hQ]; exact Q_eq _
  have hlen : ((Finset.univ : Finset (Fin (2 * n))).sort (· ≤ ·)).length = 2 * n := by
    simp [Finset.length_sort]
  have hQs : star Q = Q := by rw [hQF]; exact FF_star _
  have hQQ : Q * Q = (((2 : ℝ) ^ (2 * n) : ℝ) : ℂ) • Q := by
    rw [hQF, FF_sq, hlen]; push_cast; rfl
  have hpos : ∀ R : Finset (Fin (2 * n)), 0 ≤ star (vv v) ⬝ᵥ ((((majProd n R ⊗ₖ (1 : Op n)) * Q) *
      star (majProd n R ⊗ₖ (1 : Op n))) *ᵥ vv v) := fun R =>
    quad_nonneg Q _ _ (by positivity) hQs hQQ _
  have hsum : (0 : ℂ) ≤ ∑ R ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard r,
      star (vv v) ⬝ᵥ ((((majProd n R ⊗ₖ (1 : Op n)) * Q) * star (majProd n R ⊗ₖ (1 : Op n))) *ᵥ vv v) :=
    Finset.sum_nonneg (fun R _ => hpos R)
  have hmain : (sFun n r (proj v) : ℂ) = ∑ R ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard r,
      star (vv v) ⬝ᵥ ((((majProd n R ⊗ₖ (1 : Op n)) * Q) * star (majProd n R ⊗ₖ (1 : Op n))) *ᵥ vv v) := by
    rw [hQ]
    rw [Finset.sum_congr rfl (fun R _ => qR_eq v R)]
    rw [Finset.sum_comm]
    have h1 : ∀ S : Finset (Fin (2 * n)),
        ∑ R ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard r,
          (-1 : ℂ) ^ (R.card * S.card + (R ∩ S).card) * (t S) ^ 2 = (kraw r S.card n : ℂ) * (t S) ^ 2 := by
      intro S
      by_cases hS : Even S.card
      · rw [← Finset.sum_mul]
        congr 1
        have := sign_sum n r S
        have h2 := congrArg (fun z : ℤ => (z : ℂ)) this
        simp only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one] at h2
        rw [← h2]
        refine Finset.sum_congr rfl (fun R _ => ?_)
        rw [pow_add, (hS.mul_left R.card).neg_one_pow, one_mul]
      · have : t S = 0 := hodd S (Nat.not_even_iff_odd.mp hS)
        simp [this]
    rw [Finset.sum_congr rfl (fun S _ => h1 S)]
    rw [sum_by_card]
    rw [Finset.card_univ, Fintype.card_fin]
    have h3 : ∀ k ∈ Finset.range (2 * n + 1),
        ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k, (kraw r S.card n : ℂ) * (t S) ^ 2 =
        (kraw r k n : ℂ) * ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k, (t S) ^ 2 := by
      intro k _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun S hS => ?_)
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl h3]
    rw [even_reduce (fun k => (kraw r k n : ℂ) * ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k, (t S) ^ 2)
      (by
        intro k hk
        have : ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k, (t S) ^ 2 = 0 := by
          refine Finset.sum_eq_zero (fun S hS => ?_)
          rw [hodd S (by rw [(Finset.mem_powersetCard.mp hS).2]; exact hk)]; simp
        simp [this]) n]
    unfold sFun sectorPurity
    push_cast
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S hS => ?_)
    have hc := (Finset.mem_powersetCard.mp hS).2
    have := re_sq v S ℓ hc
    push_cast at this
    have e : ((-1 : ℂ) ^ ℓ) * ((-1 : ℂ) ^ ℓ) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    rw [this]
    simp only [htdef]
    linear_combination ((kraw r (2 * ℓ) n : ℂ) * (star v ⬝ᵥ majProd n S *ᵥ v) ^ 2) * e
  have : (0 : ℂ) ≤ (sFun n r (proj v) : ℂ) := hmain ▸ hsum
  exact Complex.zero_le_real.mp this

