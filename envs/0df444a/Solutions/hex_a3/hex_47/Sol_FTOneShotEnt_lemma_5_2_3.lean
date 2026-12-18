-- Prove2me | solution 1 for FTOneShotEnt.lemma_5_2_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:15:27.03655+00:00
-- url     : https://prove2.me/submissions/8bf9bb56-32f8-45a3-915b-05c148b5ca3c

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits
import Definitions.hex_e0.hex_76.Def_FTOneShotEnt_Noise
import Definitions.hex_fa.hex_9d.Def_FTOneShotEnt_Moves

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Matrix FTOneShotEnt

namespace F511

variable {V : Type*} [Fintype V] [DecidableEq V]

def IsPh (c : ℂ) : Prop := star c * c = 1

lemma isPh_one : IsPh 1 := by simp [IsPh]
lemma isPh_neg_one : IsPh (-1) := by simp [IsPh]
lemma isPh_mul {a b : ℂ} (ha : IsPh a) (hb : IsPh b) : IsPh (a * b) := by
  unfold IsPh at *
  rw [star_mul', show star a * star b * (a * b) = (star a * a) * (star b * b) by ring, ha, hb, one_mul]
lemma isPh_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, IsPh (f i)) :
    IsPh (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsPh]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isPh_mul (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma tensorOp_mul (A B : V → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorOp A * tensorOp B = tensorOp (fun v => A v * B v) := by
  ext i j
  simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]

lemma tensorOp_smul (c : V → ℂ) (A : V → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorOp (fun v => c v • A v) = (∏ v, c v) • tensorOp A := by
  ext i j
  simp only [tensorOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma tensorOp_update_smul (f : V → Matrix (Fin 2) (Fin 2) ℂ) (q : V) (c : ℂ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorOp (Function.update f q (c • M)) = c • tensorOp (Function.update f q M) := by
  ext i j
  simp only [tensorOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q),
    ← Finset.mul_prod_erase Finset.univ (fun v => Function.update f q M v (i v) (j v)) (Finset.mem_univ q)]
  simp only [Function.update_self, Matrix.smul_apply, smul_eq_mul]
  rw [mul_assoc]
  congr 2
  refine Finset.prod_congr rfl (fun v hv => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hv), Function.update_of_ne (Finset.ne_of_mem_erase hv)]

lemma tensorOp_one : tensorOp (fun _ : V => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext i j
  simp only [tensorOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨v, hv⟩ : ∃ v, i v ≠ j v := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

lemma tensorOp_ct (A : V → Matrix (Fin 2) (Fin 2) ℂ) : (tensorOp A)ᴴ = tensorOp (fun v => (A v)ᴴ) := by
  ext i j
  simp only [tensorOp, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

/-! Single-qubit Pauli algebra -/

def psgn (P Q : Pauli) : ℂ := if P.2 = 1 ∧ Q.1 = 1 then -1 else 1

lemma isPh_psgn (P Q : Pauli) : IsPh (psgn P Q) := by
  unfold psgn; split_ifs
  · exact isPh_neg_one
  · exact isPh_one

lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma pmat_mul (P Q : Pauli) : P.mat * Q.mat = psgn P Q • (P + Q).mat := by
  obtain ⟨a, b⟩ := P; obtain ⟨c, d⟩ := Q
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    rcases fin2_cases c with rfl | rfl <;> rcases fin2_cases d with rfl | rfl <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Pauli.mat, matX, matZ, psgn, Matrix.mul_apply, Fin.sum_univ_two] <;> rfl

lemma pmat_ct_mul (P : Pauli) : (P.mat)ᴴ * P.mat = 1 := by
  obtain ⟨a, b⟩ := P
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Pauli.mat, matX, matZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

lemma pmat_mul_ct (P : Pauli) : P.mat * (P.mat)ᴴ = 1 := by
  obtain ⟨a, b⟩ := P
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Pauli.mat, matX, matZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

lemma pmat_zero : (0 : Pauli).mat = 1 := by
  simp [Pauli.mat]

lemma meas_comm (b : Fin 2) (P : Pauli) :
    ketbra b b * P.mat = P.mat * ketbra (b + P.1) (b + P.1) := by
  obtain ⟨a, z⟩ := P
  rcases fin2_cases b with rfl | rfl <;> rcases fin2_cases a with rfl | rfl <;>
    rcases fin2_cases z with rfl | rfl <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Pauli.mat, matX, matZ, ketbra, Matrix.mul_apply, Fin.sum_univ_two] <;> rfl

def prepSgn (y : Fin 2) (P : Pauli) : ℂ := if P.2 = 1 ∧ y + P.1 = 1 then -1 else 1

lemma isPh_prepSgn (y : Fin 2) (P : Pauli) : IsPh (prepSgn y P) := by
  unfold prepSgn; split_ifs
  · exact isPh_neg_one
  · exact isPh_one

lemma prep_comm (y : Fin 2) (P : Pauli) :
    ketbra 0 y * P.mat = prepSgn y P • ((0 : Pauli).mat * ketbra 0 (y + P.1)) := by
  obtain ⟨a, z⟩ := P
  rcases fin2_cases y with rfl | rfl <;> rcases fin2_cases a with rfl | rfl <;>
    rcases fin2_cases z with rfl | rfl <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Pauli.mat, matX, matZ, ketbra, prepSgn, Matrix.mul_apply, Fin.sum_univ_two] <;> rfl

/-! Pauli strings -/

lemma pauliOp_mul (P Q : V → Pauli) :
    pauliOp P * pauliOp Q = (∏ v, psgn (P v) (Q v)) • pauliOp (P + Q) := by
  unfold pauliOp
  rw [tensorOp_mul, ← tensorOp_smul]
  congr 1
  funext v
  rw [pmat_mul]
  rfl

lemma pauliOp_comm (P Q : V → Pauli) : ∃ c : ℂ, IsPh c ∧
    pauliOp P * pauliOp Q = c • (pauliOp Q * pauliOp P) := by
  refine ⟨(∏ v, psgn (P v) (Q v)) * (∏ v, psgn (Q v) (P v)),
    isPh_mul (isPh_prod _ _ (fun v _ => isPh_psgn _ _)) (isPh_prod _ _ (fun v _ => isPh_psgn _ _)), ?_⟩
  rw [pauliOp_mul, pauliOp_mul, smul_smul, add_comm Q P]
  congr 1
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  have : ∀ v, psgn (Q v) (P v) * psgn (Q v) (P v) = 1 := by
    intro v; unfold psgn; split_ifs <;> norm_num
  simp [this]

lemma pauliOp_ct_mul (P : V → Pauli) : (pauliOp P)ᴴ * pauliOp P = 1 := by
  unfold pauliOp
  rw [tensorOp_ct, tensorOp_mul]
  simp only [pmat_ct_mul]
  exact tensorOp_one

lemma pauliOp_mul_ct (P : V → Pauli) : pauliOp P * (pauliOp P)ᴴ = 1 := by
  unfold pauliOp
  rw [tensorOp_ct, tensorOp_mul]
  simp only [pmat_mul_ct]
  exact tensorOp_one

lemma pauliOp_zero : pauliOp (0 : V → Pauli) = 1 := by
  unfold pauliOp
  simp only [Pi.zero_apply, pmat_zero]
  exact tensorOp_one

lemma one_ne_zero_op : (1 : Op V) ≠ 0 := by
  intro h
  have := congrFun (congrFun h (fun _ => 0)) (fun _ => 0)
  simp at this

lemma isPh_of_unitary_smul (c : ℂ) (P : V → Pauli)
    (h : (c • pauliOp P) * (c • pauliOp P)ᴴ = 1) : IsPh c := by
  rw [Matrix.conjTranspose_smul, smul_mul_smul, pauliOp_mul_ct] at h
  have h2 := congrFun (congrFun h (fun _ => 0)) (fun _ => 0)
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
  unfold IsPh
  rw [mul_comm]
  exact h2

/-! pushing a Pauli string through a single-qubit operator -/

lemma push_onQubit (q : V) (A B : Matrix (Fin 2) (Fin 2) ℂ) (R R' : V → Pauli)
    (hR : ∀ v, v ≠ q → R' v = R v) (c : ℂ) (h : A * (R q).mat = c • ((R' q).mat * B)) :
    onQubit q A * pauliOp R = c • (pauliOp R' * onQubit q B) := by
  unfold onQubit pauliOp
  rw [tensorOp_mul, tensorOp_mul]
  have e1 : (fun v => Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) q A v * (R v).mat) =
      Function.update (fun v => (R v).mat) q (c • ((R' q).mat * B)) := by
    funext v
    by_cases hv : v = q
    · subst hv; simp [h]
    · simp [Function.update_of_ne hv]
  have e2 : (fun v => (R' v).mat * Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) q B v) =
      Function.update (fun v => (R v).mat) q ((R' q).mat * B) := by
    funext v
    by_cases hv : v = q
    · subst hv; simp
    · simp [Function.update_of_ne hv, hR v hv]
  rw [e1, e2, tensorOp_update_smul]

/-- the Clifford image of a single-qubit Pauli -/
noncomputable def c1img (U : Matrix (Fin 2) (Fin 2) ℂ) (P : Pauli) : Pauli := by
  classical
  exact if h : ∃ Q : Pauli, ∃ c : ℂ, U * P.mat * Uᴴ = c • Q.mat then h.choose else P

lemma c1img_spec (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : IsClifford1 U) (P : Pauli) :
    ∃ c : ℂ, IsPh c ∧ U * P.mat = c • ((c1img U P).mat * U) := by
  have hex := hU.2 P
  have hc : U * P.mat * Uᴴ = hex.choose_spec.choose • (c1img U P).mat := by
    unfold c1img
    rw [dif_pos hex]
    exact hex.choose_spec.choose_spec
  set c := hex.choose_spec.choose
  have hUU : Uᴴ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').mp hU.1; rwa [Matrix.star_eq_conjTranspose] at this
  have hUU' : U * Uᴴ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).mp hU.1; rwa [Matrix.star_eq_conjTranspose] at this
  refine ⟨c, ?_, ?_⟩
  · have h1 : (U * P.mat * Uᴴ) * (U * P.mat * Uᴴ)ᴴ = 1 := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc U * P.mat * Uᴴ * (U * ((P.mat)ᴴ * Uᴴ)) = U * (P.mat * (Uᴴ * U) * (P.mat)ᴴ) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUU, Matrix.mul_one, pmat_mul_ct, Matrix.mul_one, hUU']
    rw [hc, Matrix.conjTranspose_smul, smul_mul_smul, pmat_mul_ct] at h1
    have h2 := congrFun (congrFun h1 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
    unfold IsPh; rw [mul_comm]; exact h2
  · calc U * P.mat = (U * P.mat * Uᴴ) * U := by
          rw [Matrix.mul_assoc (U * P.mat), hUU, Matrix.mul_one]
      _ = c • ((c1img U P).mat * U) := by rw [hc, Matrix.smul_mul]

/-! two-qubit gates -/

lemma prod_split (q1 q2 : V) (hq : q1 ≠ q2) (g : V → ℂ) :
    ∏ v, g v = g q1 * g q2 * ∏ v ∈ (Finset.univ.erase q1).erase q2, g v := by
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ q1),
    ← Finset.mul_prod_erase (Finset.univ.erase q1) g
      (Finset.mem_erase.mpr ⟨Ne.symm hq, Finset.mem_univ q2⟩)]
  ring

lemma sum_pair (q1 q2 : V) (hq : q1 ≠ q2) (i : V → Fin 2) (f : (V → Fin 2) → ℂ) :
    ∑ k, (if (∀ v, v ≠ q1 → v ≠ q2 → k v = i v) then f k else 0) =
      ∑ a : Fin 2, ∑ b : Fin 2, f (Function.update (Function.update i q1 a) q2 b) := by
  rw [← Finset.sum_filter, ← Fintype.sum_prod_type']
  symm
  apply Finset.sum_nbij' (fun ab => Function.update (Function.update i q1 ab.1) q2 ab.2)
    (fun k => (k q1, k q2))
  · intro ab _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter, Set.mem_setOf_eq]
    intro v h1 h2
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
  · intro k _; simp
  · intro ab _
    ext <;> simp [Function.update_of_ne hq]
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    funext v
    by_cases h2 : v = q2
    · subst h2; simp
    · by_cases h1 : v = q1
      · subst h1; simp [Function.update_of_ne h2]
      · rw [Function.update_of_ne h2, Function.update_of_ne h1, hk v h1 h2]
  · intro ab _; rfl

lemma onPair_apply (q1 q2 : V) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i k : V → Fin 2) :
    onPair q1 q2 U i k =
      if (∀ v, v ≠ q1 → v ≠ q2 → i v = k v) then U (i q1, i q2) (k q1, k q2) else 0 := by
  simp only [onPair, Matrix.of_apply]
  split_ifs with h
  · rw [Finset.prod_eq_one, mul_one]
    intro v _
    split_ifs with h1 h2
    · rfl
    · rfl
    · push_neg at h1; exact absurd (h v h1.1 h1.2) h2
  · push_neg at h
    obtain ⟨v, h1, h2, h3⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ v), mul_zero]
    simp [h1, h2, h3]

noncomputable def c2img (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (P Q : Pauli) : Pauli × Pauli := by
  classical
  exact if h : ∃ PQ : Pauli × Pauli, ∃ c : ℂ,
      U * Matrix.kroneckerMap (· * ·) P.mat Q.mat * Uᴴ = c • Matrix.kroneckerMap (· * ·) PQ.1.mat PQ.2.mat
    then h.choose else (P, Q)

lemma kron_unitary (P Q : Pauli) :
    Matrix.kroneckerMap (· * ·) P.mat Q.mat * (Matrix.kroneckerMap (· * ·) P.mat Q.mat)ᴴ = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, pmat_mul_ct, pmat_mul_ct,
    Matrix.one_kronecker_one]

lemma c2img_spec (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hU : IsClifford2 U) (P Q : Pauli) :
    ∃ c : ℂ, IsPh c ∧ U * Matrix.kroneckerMap (· * ·) P.mat Q.mat =
      c • (Matrix.kroneckerMap (· * ·) (c2img U P Q).1.mat (c2img U P Q).2.mat * U) := by
  obtain ⟨P', Q', c0, h0⟩ := hU.2 P Q
  have hex : ∃ PQ : Pauli × Pauli, ∃ c : ℂ,
      U * Matrix.kroneckerMap (· * ·) P.mat Q.mat * Uᴴ = c • Matrix.kroneckerMap (· * ·) PQ.1.mat PQ.2.mat :=
    ⟨(P', Q'), c0, h0⟩
  have hc : U * Matrix.kroneckerMap (· * ·) P.mat Q.mat * Uᴴ =
      hex.choose_spec.choose • Matrix.kroneckerMap (· * ·) (c2img U P Q).1.mat (c2img U P Q).2.mat := by
    unfold c2img
    rw [dif_pos hex]
    exact hex.choose_spec.choose_spec
  set c := hex.choose_spec.choose
  have hUU : Uᴴ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').mp hU.1; rwa [Matrix.star_eq_conjTranspose] at this
  have hUU' : U * Uᴴ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).mp hU.1; rwa [Matrix.star_eq_conjTranspose] at this
  refine ⟨c, ?_, ?_⟩
  · have h1 : (U * Matrix.kroneckerMap (· * ·) P.mat Q.mat * Uᴴ) *
        (U * Matrix.kroneckerMap (· * ·) P.mat Q.mat * Uᴴ)ᴴ = 1 := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc U * Matrix.kroneckerMap (· * ·) P.mat Q.mat * Uᴴ *
            (U * ((Matrix.kroneckerMap (· * ·) P.mat Q.mat)ᴴ * Uᴴ))
          = U * (Matrix.kroneckerMap (· * ·) P.mat Q.mat * (Uᴴ * U) *
            (Matrix.kroneckerMap (· * ·) P.mat Q.mat)ᴴ) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUU, Matrix.mul_one, kron_unitary, Matrix.mul_one, hUU']
    rw [hc, Matrix.conjTranspose_smul, smul_mul_smul, kron_unitary] at h1
    have h2 := congrFun (congrFun h1 (0, 0)) (0, 0)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
    unfold IsPh; rw [mul_comm]; exact h2
  · calc U * Matrix.kroneckerMap (· * ·) P.mat Q.mat
        = (U * Matrix.kroneckerMap (· * ·) P.mat Q.mat * Uᴴ) * U := by
          rw [Matrix.mul_assoc (U * _), hUU, Matrix.mul_one]
      _ = _ := by rw [hc, Matrix.smul_mul]

lemma push_onPair (q1 q2 : V) (hq : q1 ≠ q2) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (R R' : V → Pauli) (hR : ∀ v, v ≠ q1 → v ≠ q2 → R' v = R v) (c : ℂ)
    (h : U * Matrix.kroneckerMap (· * ·) (R q1).mat (R q2).mat =
      c • (Matrix.kroneckerMap (· * ·) (R' q1).mat (R' q2).mat * U)) :
    onPair q1 q2 U * pauliOp R = c • (pauliOp R' * onPair q1 q2 U) := by
  ext i j
  have hL : (onPair q1 q2 U * pauliOp R) i j =
      (U * Matrix.kroneckerMap (· * ·) (R q1).mat (R q2).mat) (i q1, i q2) (j q1, j q2) *
        ∏ v ∈ (Finset.univ.erase q1).erase q2, (R v).mat (i v) (j v) := by
    rw [Matrix.mul_apply]
    simp only [onPair_apply, ite_mul, zero_mul]
    have := sum_pair q1 q2 hq i (fun k => U (i q1, i q2) (k q1, k q2) * pauliOp R k j)
    rw [show (∑ k : V → Fin 2, if (∀ v, v ≠ q1 → v ≠ q2 → i v = k v) then
        U (i q1, i q2) (k q1, k q2) * pauliOp R k j else 0) =
        ∑ k : V → Fin 2, if (∀ v, v ≠ q1 → v ≠ q2 → k v = i v) then
        U (i q1, i q2) (k q1, k q2) * pauliOp R k j else 0 by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      congr 1
      exact propext ⟨fun h v h1 h2 => (h v h1 h2).symm, fun h v h1 h2 => (h v h1 h2).symm⟩]
    rw [this, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp only [pauliOp, tensorOp, Matrix.of_apply, Matrix.kroneckerMap_apply]
    rw [prod_split q1 q2 hq]
    simp only [Function.update_self, Function.update_of_ne hq, Function.update_of_ne (Ne.symm hq)]
    have hrest : ∏ v ∈ (Finset.univ.erase q1).erase q2,
        (R v).mat (Function.update (Function.update i q1 a) q2 b v) (j v) =
        ∏ v ∈ (Finset.univ.erase q1).erase q2, (R v).mat (i v) (j v) := by
      refine Finset.prod_congr rfl (fun v hv => ?_)
      have h2 : v ≠ q2 := Finset.ne_of_mem_erase hv
      have h1 : v ≠ q1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)
      rw [Function.update_of_ne h2, Function.update_of_ne h1]
    rw [hrest]; ring
  have hR' : (pauliOp R' * onPair q1 q2 U) i j =
      (Matrix.kroneckerMap (· * ·) (R' q1).mat (R' q2).mat * U) (i q1, i q2) (j q1, j q2) *
        ∏ v ∈ (Finset.univ.erase q1).erase q2, (R v).mat (i v) (j v) := by
    rw [Matrix.mul_apply]
    simp only [onPair_apply, mul_ite, mul_zero]
    have := sum_pair q1 q2 hq j (fun k => pauliOp R' i k * U (k q1, k q2) (j q1, j q2))
    rw [this, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp only [pauliOp, tensorOp, Matrix.of_apply, Matrix.kroneckerMap_apply]
    rw [prod_split q1 q2 hq]
    simp only [Function.update_self, Function.update_of_ne hq, Function.update_of_ne (Ne.symm hq)]
    have hrest : ∏ v ∈ (Finset.univ.erase q1).erase q2,
        (R' v).mat (i v) (Function.update (Function.update j q1 a) q2 b v) =
        ∏ v ∈ (Finset.univ.erase q1).erase q2, (R v).mat (i v) (j v) := by
      refine Finset.prod_congr rfl (fun v hv => ?_)
      have h2 : v ≠ q2 := Finset.ne_of_mem_erase hv
      have h1 : v ≠ q1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)
      rw [Function.update_of_ne h2, Function.update_of_ne h1, hR v h1 h2]
    rw [hrest]; ring
  rw [hL, Matrix.smul_apply, hR', h, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-! frames and the gate push -/

noncomputable def ctrlP (S : Finset V) (M : Op V) : V → Pauli := by
  classical
  exact if h : ∃ P : V → Pauli, (∀ v, v ∉ S → P v = Pauli.I) ∧ ∃ c : ℂ, M = c • pauliOp P
    then h.choose else 0

noncomputable def pushGate (x : Record) : Gate V → (V → Pauli) → (V → Pauli)
  | Gate.idle _, R => R
  | Gate.prep q, R => Function.update R q 0
  | Gate.meas _ _, R => R
  | Gate.u1 q U, R => Function.update R q (c1img U (R q))
  | Gate.u2 q1 q2 U, R =>
      Function.update (Function.update R q1 (c2img U (R q1) (R q2)).1) q2 (c2img U (R q1) (R q2)).2
  | Gate.ctrl S U, R => ctrlP S (U x) + R

noncomputable def strip : Gate V → List (Gate V)
  | Gate.ctrl S _ => S.toList.map Gate.idle
  | g => [g]

def GoodGate (x : Record) : Gate V → Prop
  | Gate.u1 _ U => IsClifford1 U
  | Gate.u2 q1 q2 U => q1 ≠ q2 ∧ IsClifford2 U
  | Gate.ctrl S U => U x ∈ Matrix.unitaryGroup (V → Fin 2) ℂ ∧
      ∃ P : V → Pauli, (∀ v, v ∉ S → P v = Pauli.I) ∧ ∃ c : ℂ, U x = c • pauliOp P
  | _ => True

lemma layerKraus_idles (L : List V) (x : Record) (y : V → Fin 2) :
    layerKraus (L.map Gate.idle) x y = 1 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    unfold layerKraus at ih ⊢
    simp only [List.map_cons, List.prod_cons, Gate.kraus, Matrix.one_mul]
    exact ih

lemma ctrlP_spec (S : Finset V) (M : Op V)
    (h : ∃ P : V → Pauli, (∀ v, v ∉ S → P v = Pauli.I) ∧ ∃ c : ℂ, M = c • pauliOp P) :
    (∀ v, v ∉ S → ctrlP S M v = Pauli.I) ∧ ∃ c : ℂ, M = c • pauliOp (ctrlP S M) := by
  unfold ctrlP
  rw [dif_pos h]
  exact h.choose_spec

lemma push_gate (x x' : Record) (y y' : V → Fin 2) (g : Gate V) (R : V → Pauli) (hg : GoodGate x g)
    (hmeas : ∀ q l, g = Gate.meas q l → x' l = x l + (R q).1)
    (hprep : ∀ q, g = Gate.prep q → y' q = y q + (R q).1) :
    ∃ c : ℂ, IsPh c ∧ Gate.kraus x y g * pauliOp R =
      c • (pauliOp (pushGate x g R) * layerKraus (strip g) x' y') := by
  cases g with
  | idle q =>
    refine ⟨1, isPh_one, ?_⟩
    simp [Gate.kraus, pushGate, strip, layerKraus]
  | prep q =>
    refine ⟨prepSgn (y q) (R q), isPh_prepSgn _ _, ?_⟩
    simp only [Gate.kraus, pushGate, strip, layerKraus, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, Matrix.mul_one]
    apply push_onQubit
    · intro v hv; rw [Function.update_of_ne hv]
    · rw [Function.update_self, hprep q rfl]
      exact prep_comm (y q) (R q)
  | meas q l =>
    refine ⟨1, isPh_one, ?_⟩
    simp only [Gate.kraus, pushGate, strip, layerKraus, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, Matrix.mul_one]
    apply push_onQubit
    · intro v hv; rfl
    · rw [one_smul, hmeas q l rfl]
      exact meas_comm (x l) (R q)
  | u1 q U =>
    obtain ⟨c, hc, h⟩ := c1img_spec U hg (R q)
    refine ⟨c, hc, ?_⟩
    simp only [Gate.kraus, pushGate, strip, layerKraus, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, Matrix.mul_one]
    apply push_onQubit
    · intro v hv; rw [Function.update_of_ne hv]
    · rw [Function.update_self]; exact h
  | u2 q1 q2 U =>
    obtain ⟨hne, hU⟩ := hg
    obtain ⟨c, hc, h⟩ := c2img_spec U hU (R q1) (R q2)
    refine ⟨c, hc, ?_⟩
    simp only [Gate.kraus, pushGate, strip, layerKraus, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, Matrix.mul_one]
    apply push_onPair q1 q2 hne
    · intro v h1 h2; rw [Function.update_of_ne h2, Function.update_of_ne h1]
    · rw [Function.update_self, Function.update_of_ne hne, Function.update_self]
      exact h
  | ctrl S U =>
    obtain ⟨hUu, hP⟩ := hg
    obtain ⟨hsupp, c, hc⟩ := ctrlP_spec S (U x) hP
    have hph : IsPh c := by
      apply isPh_of_unitary_smul c (ctrlP S (U x))
      rw [← hc]
      have := (Matrix.mem_unitaryGroup_iff).mp hUu
      rwa [Matrix.star_eq_conjTranspose] at this
    refine ⟨c * ∏ v, psgn (ctrlP S (U x) v) (R v),
      isPh_mul hph (isPh_prod _ _ (fun v _ => isPh_psgn _ _)), ?_⟩
    simp only [Gate.kraus, pushGate, strip]
    rw [layerKraus_idles, Matrix.mul_one]
    calc U x * pauliOp R = (c • pauliOp (ctrlP S (U x))) * pauliOp R := by rw [← hc]
      _ = _ := by rw [Matrix.smul_mul, pauliOp_mul, smul_smul]

lemma pushGate_off (x : Record) (g : Gate V) (R : V → Pauli) (hg : GoodGate x g) (v : V)
    (hv : v ∉ g.support) : pushGate x g R v = R v := by
  cases g with
  | idle q => rfl
  | prep q =>
    simp only [Gate.support, Finset.mem_singleton] at hv
    simp only [pushGate]; rw [Function.update_of_ne hv]
  | meas q l => rfl
  | u1 q U =>
    simp only [Gate.support, Finset.mem_singleton] at hv
    simp only [pushGate]; rw [Function.update_of_ne hv]
  | u2 q1 q2 U =>
    simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp only [pushGate]; rw [Function.update_of_ne hv.2, Function.update_of_ne hv.1]
  | ctrl S U =>
    simp only [Gate.support] at hv
    obtain ⟨hsupp, _⟩ := ctrlP_spec S (U x) hg.2
    simp only [pushGate, Pi.add_apply, hsupp v hv]
    show ((0 : Pauli) + R v) = R v
    rw [zero_add]

lemma foldr_off (x : Record) (L : List (Gate V)) (R : V → Pauli) (hL : ∀ g ∈ L, GoodGate x g)
    (v : V) (hv : ∀ g ∈ L, v ∉ g.support) : (L.foldr (pushGate x) R) v = R v := by
  induction L with
  | nil => rfl
  | cons g L ih =>
    rw [List.foldr_cons, pushGate_off x g _ (hL g List.mem_cons_self) v (hv g List.mem_cons_self)]
    exact ih (fun h hh => hL h (List.mem_cons_of_mem _ hh)) (fun h hh => hv h (List.mem_cons_of_mem _ hh))

theorem push_layer (x x' : Record) (y y' : V → Fin 2) :
    ∀ (L : List (Gate V)) (R : V → Pauli),
      L.Pairwise (fun g h => Disjoint g.support h.support) →
      (∀ g ∈ L, GoodGate x g) →
      (∀ q l, Gate.meas q l ∈ L → x' l = x l + (R q).1) →
      (∀ q, Gate.prep q ∈ L → y' q = y q + (R q).1) →
      ∃ c : ℂ, IsPh c ∧ layerKraus L x y * pauliOp R =
        c • (pauliOp (L.foldr (pushGate x) R) * layerKraus (L.flatMap strip) x' y') := by
  intro L
  induction L with
  | nil =>
    intro R _ _ _ _
    refine ⟨1, isPh_one, ?_⟩
    simp [layerKraus]
  | cons g L ih =>
    intro R hpw hgood hm hp
    rw [List.pairwise_cons] at hpw
    obtain ⟨c1, hc1, h1⟩ := ih R hpw.2 (fun h hh => hgood h (List.mem_cons_of_mem _ hh))
      (fun q l hq => hm q l (List.mem_cons_of_mem _ hq)) (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    have hoff : ∀ v ∈ g.support, (L.foldr (pushGate x) R) v = R v := by
      intro v hv
      apply foldr_off x L R (fun h hh => hgood h (List.mem_cons_of_mem _ hh)) v
      intro h hh hvh
      exact Finset.disjoint_left.mp (hpw.1 h hh) hv hvh
    obtain ⟨c2, hc2, h2⟩ := push_gate x x' y y' g (L.foldr (pushGate x) R) (hgood g List.mem_cons_self)
      (fun q l hg => by
        subst hg
        rw [hoff q (by simp [Gate.support])]
        exact hm q l List.mem_cons_self)
      (fun q hg => by
        subst hg
        rw [hoff q (by simp [Gate.support])]
        exact hp q List.mem_cons_self)
    refine ⟨c1 * c2, isPh_mul hc1 hc2, ?_⟩
    have e1 : layerKraus (g :: L) x y = Gate.kraus x y g * layerKraus L x y := by
      simp [layerKraus]
    have e2 : layerKraus ((g :: L).flatMap strip) x' y' =
        layerKraus (strip g) x' y' * layerKraus (L.flatMap strip) x' y' := by
      simp [layerKraus, List.flatMap_cons, List.map_append, List.prod_append]
    rw [e1, e2, List.foldr_cons, Matrix.mul_assoc, h1, Matrix.mul_smul, ← Matrix.mul_assoc, h2,
      Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

/-! labels -/

lemma measLabel_some (g : Gate V) (l : ℕ) : g.measLabel? = some l ↔ ∃ q, g = Gate.meas q l := by
  cases g <;> simp [Gate.measLabel?]

lemma mem_flatten_getD (layers : List (List (Gate V))) (g : Gate V) :
    g ∈ layers.flatten ↔ ∃ t, g ∈ layers.getD t [] := by
  rw [List.mem_flatten]
  constructor
  · rintro ⟨L, hL, hg⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hL
    exact ⟨t, by rw [List.getD_eq_getElem _ _ ht]; exact hg⟩
  · rintro ⟨t, ht⟩
    by_cases h : t < layers.length
    · rw [List.getD_eq_getElem _ _ h] at ht
      exact ⟨_, List.getElem_mem h, ht⟩
    · rw [List.getD_eq_default _ _ (by omega)] at ht
      simp at ht

lemma mem_take_flatten_getD (layers : List (List (Gate V))) (g : Gate V) (t : ℕ) :
    g ∈ (layers.take t).flatten ↔ ∃ s, s < t ∧ g ∈ layers.getD s [] := by
  rw [mem_flatten_getD]
  constructor
  · rintro ⟨s, hs⟩
    by_cases h : s < (layers.take t).length
    · rw [List.getD_eq_getElem _ _ h, List.getElem_take] at hs
      simp only [List.length_take] at h
      refine ⟨s, by omega, ?_⟩
      rw [List.getD_eq_getElem _ _ (by omega)]; exact hs
    · rw [List.getD_eq_default _ _ (by omega)] at hs
      simp at hs
  · rintro ⟨s, hst, hs⟩
    refine ⟨s, ?_⟩
    by_cases h : s < layers.length
    · rw [List.getD_eq_getElem _ _ h] at hs
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take]
      exact hs
    · rw [List.getD_eq_default _ _ (by omega)] at hs
      simp at hs

lemma mem_measLabels (C : Circuit V) (l : ℕ) :
    l ∈ C.measLabels ↔ ∃ t q, Gate.meas q l ∈ C.layerAt t := by
  simp only [Circuit.measLabels, Circuit.measLabelList, List.mem_toFinset, List.mem_filterMap,
    measLabel_some]
  constructor
  · rintro ⟨g, hg, q, rfl⟩
    obtain ⟨t, ht⟩ := (mem_flatten_getD _ _).mp hg
    exact ⟨t, q, ht⟩
  · rintro ⟨t, q, h⟩
    exact ⟨_, (mem_flatten_getD _ _).mpr ⟨t, h⟩, q, rfl⟩

lemma mem_labelsBefore (C : Circuit V) (t l : ℕ) :
    l ∈ C.labelsBefore t ↔ ∃ s q, s < t ∧ Gate.meas q l ∈ C.layerAt s := by
  simp only [Circuit.labelsBefore, List.mem_toFinset, List.mem_filterMap, measLabel_some]
  constructor
  · rintro ⟨g, hg, q, rfl⟩
    obtain ⟨s, hs, h⟩ := (mem_take_flatten_getD _ _ _).mp hg
    exact ⟨s, q, hs, h⟩
  · rintro ⟨s, q, hs, h⟩
    exact ⟨_, (mem_take_flatten_getD _ _ _).mpr ⟨s, hs, h⟩, q, rfl⟩

lemma elem_uniq {α β : Type*} (f : α → Option β) :
    ∀ (L : List α), (L.filterMap f).Nodup → ∀ a ∈ L, ∀ b ∈ L, ∀ l, f a = some l → f b = some l → a = b := by
  intro L
  induction L with
  | nil => intro _ a ha; simp at ha
  | cons c L ih =>
    intro hnd a ha b hb l hfa hfb
    rcases hfc : f c with _ | m
    · rw [List.filterMap_cons_none hfc] at hnd
      have ha' : a ∈ L := by
        rcases List.mem_cons.mp ha with rfl | h
        · rw [hfc] at hfa; simp at hfa
        · exact h
      have hb' : b ∈ L := by
        rcases List.mem_cons.mp hb with rfl | h
        · rw [hfc] at hfb; simp at hfb
        · exact h
      exact ih hnd a ha' b hb' l hfa hfb
    · rw [List.filterMap_cons_some hfc, List.nodup_cons] at hnd
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exfalso
          rw [hfc] at hfa; injection hfa with hml
          exact hnd.1 (hml ▸ List.mem_filterMap.mpr ⟨b, hb', hfb⟩)
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exfalso
          rw [hfc] at hfb; injection hfb with hml
          exact hnd.1 (hml ▸ List.mem_filterMap.mpr ⟨a, ha', hfa⟩)
        · exact ih hnd.2 a ha' b hb' l hfa hfb

lemma loc_uniq : ∀ (layers : List (List (Gate V))),
    (layers.flatten.filterMap Gate.measLabel?).Nodup →
    ∀ (t t' : ℕ) (q q' : V) (l : ℕ), Gate.meas q l ∈ layers.getD t [] →
      Gate.meas q' l ∈ layers.getD t' [] → t = t' ∧ q = q' := by
  intro layers
  induction layers with
  | nil => intro _ t t' q q' l h; simp at h
  | cons L Ls ih =>
    intro hnd t t' q q' l h1 h2
    rw [List.flatten_cons, List.filterMap_append, List.nodup_append] at hnd
    obtain ⟨hnd1, hnd2, hdis⟩ := hnd
    rcases t with _ | s <;> rcases t' with _ | s'
    · simp only [List.getD_cons_zero] at h1 h2
      have := elem_uniq Gate.measLabel? L hnd1 _ h1 _ h2 l rfl rfl
      injection this with hq
      exact ⟨rfl, hq⟩
    · exfalso
      simp only [List.getD_cons_zero, List.getD_cons_succ] at h1 h2
      have hm1 : l ∈ L.filterMap Gate.measLabel? := List.mem_filterMap.mpr ⟨_, h1, rfl⟩
      have hm2 : l ∈ Ls.flatten.filterMap Gate.measLabel? :=
        List.mem_filterMap.mpr ⟨_, (mem_flatten_getD _ _).mpr ⟨s', h2⟩, rfl⟩
      exact hdis l hm1 l hm2 rfl
    · exfalso
      simp only [List.getD_cons_zero, List.getD_cons_succ] at h1 h2
      have hm1 : l ∈ L.filterMap Gate.measLabel? := List.mem_filterMap.mpr ⟨_, h2, rfl⟩
      have hm2 : l ∈ Ls.flatten.filterMap Gate.measLabel? :=
        List.mem_filterMap.mpr ⟨_, (mem_flatten_getD _ _).mpr ⟨s, h1⟩, rfl⟩
      exact hdis l hm1 l hm2 rfl
    · simp only [List.getD_cons_succ] at h1 h2
      obtain ⟨h, hq⟩ := ih hnd2 s s' q q' l h1 h2
      exact ⟨by rw [h], hq⟩

/-! frames along the circuit -/

noncomputable def frame (C : Circuit V) (x : Record) : ℕ → (V → Pauli)
  | 0 => 0
  | t + 1 => (C.layerAt t).foldr (pushGate x) (frame C x t)

lemma labelsBefore_mono (C : Circuit V) (t : ℕ) : C.labelsBefore t ⊆ C.labelsBefore (t + 1) := by
  intro l hl
  rw [mem_labelsBefore] at hl ⊢
  obtain ⟨s, q, hs, h⟩ := hl
  exact ⟨s, q, by omega, h⟩

lemma pushGate_congr (x z : Record) (g : Gate V) (R : V → Pauli)
    (h : ∀ S U, g = Gate.ctrl S U → U x = U z) : pushGate x g R = pushGate z g R := by
  cases g with
  | ctrl S U => simp only [pushGate, h S U rfl]
  | _ => rfl

lemma foldr_congr (x z : Record) : ∀ (L : List (Gate V)) (R : V → Pauli),
    (∀ g ∈ L, ∀ R, pushGate x g R = pushGate z g R) →
    L.foldr (pushGate x) R = L.foldr (pushGate z) R := by
  intro L
  induction L with
  | nil => intro R _; rfl
  | cons g L ihL =>
    intro R hL
    rw [List.foldr_cons, List.foldr_cons, ihL R (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')),
      hL g List.mem_cons_self]

lemma frame_congr (C : Circuit V) (hwf : ∀ t, ∀ g ∈ C.layerAt t, C.gateWF t g) (x z : Record) :
    ∀ t, (∀ l ∈ C.labelsBefore t, x l = z l) → frame C x t = frame C z t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    have h' : ∀ l ∈ C.labelsBefore t, x l = z l := fun l hl => h l (labelsBefore_mono C t hl)
    simp only [frame]
    rw [ih h']
    have hL : ∀ g ∈ C.layerAt t, ∀ R, pushGate x g R = pushGate z g R := by
      intro g hg R
      apply pushGate_congr
      intro S U hgS
      subst hgS
      have := hwf t _ hg
      exact this.2 x z h'
    exact foldr_congr x z _ _ hL

/-! relabelling of the record -/

section Relabel
variable (C : Circuit V)

noncomputable def loc (l : C.measLabels) : ℕ × V :=
  (((mem_measLabels C l.1).mp l.2).choose, ((mem_measLabels C l.1).mp l.2).choose_spec.choose)

lemma loc_spec (l : C.measLabels) : Gate.meas (loc C l).2 l.1 ∈ C.layerAt (loc C l).1 :=
  ((mem_measLabels C l.1).mp l.2).choose_spec.choose_spec

noncomputable def phi (z : C.measLabels → Fin 2) : C.measLabels → Fin 2 :=
  fun l => z l + (frame C (C.extLabels z) (loc C l).1 (loc C l).2).1

lemma extLabels_apply (z : C.measLabels → Fin 2) (l : ℕ) (hl : l ∈ C.measLabels) :
    C.extLabels z l = z ⟨l, hl⟩ := by
  simp only [Circuit.extLabels, dif_pos hl]

lemma phi_prop (hnd : C.measLabelList.Nodup) (z : C.measLabels → Fin 2) (t : ℕ) (q : V) (l : ℕ)
    (h : Gate.meas q l ∈ C.layerAt t) :
    C.extLabels (phi C z) l = C.extLabels z l + (frame C (C.extLabels z) t q).1 := by
  have hl : l ∈ C.measLabels := (mem_measLabels C l).mpr ⟨t, q, h⟩
  rw [extLabels_apply C _ l hl, extLabels_apply C _ l hl]
  simp only [phi]
  have hu := loc_uniq C.layers hnd (loc C ⟨l, hl⟩).1 t (loc C ⟨l, hl⟩).2 q l (loc_spec C ⟨l, hl⟩) h
  rw [hu.1, hu.2]

lemma phi_inj (hnd : C.measLabelList.Nodup) (hwf : ∀ t, ∀ g ∈ C.layerAt t, C.gateWF t g) :
    Function.Injective (phi C) := by
  intro z z' hzz
  have key : ∀ t, ∀ l ∈ C.labelsBefore t, C.extLabels z l = C.extLabels z' l := by
    intro t
    induction t with
    | zero =>
      intro l hl
      obtain ⟨s, q, hs, _⟩ := (mem_labelsBefore C 0 l).mp hl
      omega
    | succ t ih =>
      intro l hl
      obtain ⟨s, q, hs, h⟩ := (mem_labelsBefore C (t + 1) l).mp hl
      by_cases hst : s < t
      · exact ih l ((mem_labelsBefore C t l).mpr ⟨s, q, hst, h⟩)
      · have hs' : s = t := by omega
        subst hs'
        have hfr := frame_congr C hwf (C.extLabels z) (C.extLabels z') s ih
        have e1 := phi_prop C hnd z s q l h
        have e2 := phi_prop C hnd z' s q l h
        rw [hzz, e2, hfr] at e1
        exact (add_right_cancel e1).symm
  funext ⟨l, hl⟩
  obtain ⟨t, q, h⟩ := (mem_measLabels C l).mp hl
  have := key (t + 1) l ((mem_labelsBefore C (t + 1) l).mpr ⟨t, q, by omega, h⟩)
  rwa [extLabels_apply C _ l hl, extLabels_apply C _ l hl] at this

noncomputable def psi (z : C.measLabels → Fin 2) (y : Fin C.depth → V → Fin 2) :
    Fin C.depth → V → Fin 2 := by
  classical
  exact fun t v => y t v + (if C.IsPrepAt t v then (frame C (C.extLabels z) t v).1 else 0)

lemma psi_invol (z : C.measLabels → Fin 2) (y : Fin C.depth → V → Fin 2) :
    psi C z (psi C z y) = y := by
  funext t v
  simp only [psi]
  split_ifs
  · rw [add_assoc]
    have : ∀ a : Fin 2, a + a = 0 := by decide
    rw [this, add_zero]
  · simp

end Relabel

/-! the new circuit -/

section NewC
variable (C : Circuit V) (n : ℕ)

noncomputable def Wfun (z : C.measLabels → Fin 2) : Op V :=
  layerKraus (C.layerAt n) (C.extLabels z) 0 * pauliOp (frame C (C.extLabels z) n)

noncomputable def Wop (r : Record) : Op V := by
  classical
  exact if h : ∃ z : C.measLabels → Fin 2, (fun l : C.measLabels => r l.1) = phi C z
    then Wfun C n h.choose else 1

noncomputable def newLayer (t : ℕ) : List (Gate V) :=
  if t < n then (C.layerAt t).flatMap strip else [Gate.ctrl Finset.univ (Wop C n)]

noncomputable def newC : Circuit V := ⟨(List.range (n + 1)).map (newLayer C n)⟩

lemma newC_depth : (newC C n).depth = n + 1 := by simp [newC, Circuit.depth]

lemma newC_layerAt (t : ℕ) :
    (newC C n).layerAt t = if t < n + 1 then newLayer C n t else [] := by
  simp only [newC, Circuit.layerAt]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

lemma newC_layerAt_lt (t : ℕ) (ht : t < n) : (newC C n).layerAt t = (C.layerAt t).flatMap strip := by
  rw [newC_layerAt, if_pos (by omega), newLayer, if_pos ht]

lemma newC_layerAt_n : (newC C n).layerAt n = [Gate.ctrl Finset.univ (Wop C n)] := by
  rw [newC_layerAt, if_pos (by omega), newLayer, if_neg (by omega)]

lemma newC_layerAt_gt (t : ℕ) (ht : n < t) : (newC C n).layerAt t = [] := by
  rw [newC_layerAt, if_neg (by omega)]

end NewC

lemma layerAt_ge (C : Circuit V) (t : ℕ) (ht : C.depth ≤ t) : C.layerAt t = [] := by
  simp only [Circuit.layerAt]
  rw [List.getD_eq_default _ _ (by simpa [Circuit.depth] using ht)]

lemma mem_strip (g g0 : Gate V) (h : g ∈ strip g0) :
    (g = g0 ∧ ¬ g0.IsAdaptive) ∨ ∃ S U q, g0 = Gate.ctrl S U ∧ g = Gate.idle q ∧ q ∈ S := by
  cases g0 with
  | ctrl S U =>
    right
    simp only [strip, List.mem_map, Finset.mem_toList] at h
    obtain ⟨q, hq, rfl⟩ := h
    exact ⟨S, U, q, rfl, rfl, hq⟩
  | _ =>
    left
    simp only [strip, List.mem_singleton] at h
    exact ⟨h, by simp [Gate.IsAdaptive]⟩

lemma strip_self (g : Gate V) (hg : ¬ g.IsAdaptive) : strip g = [g] := by
  cases g <;> simp_all [strip, Gate.IsAdaptive]

lemma mem_flatMap_strip_of_nonadaptive (L : List (Gate V)) (g : Gate V) (hg : ¬ g.IsAdaptive)
    (hidle : ∀ q, g ≠ Gate.idle q) : g ∈ L.flatMap strip ↔ g ∈ L := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨g0, hg0, hmem⟩
    rcases mem_strip g g0 hmem with ⟨rfl, _⟩ | ⟨S, U, q, _, rfl, _⟩
    · exact hg0
    · exact absurd rfl (hidle q)
  · intro h
    exact ⟨g, h, by rw [strip_self g hg]; exact List.mem_singleton_self g⟩

/-! partial products -/

noncomputable def PP (C : Circuit V) (f : ℕ → V → Pauli) (r : Record) (yy : ℕ → V → Fin 2)
    (k : ℕ) : Op V :=
  ((List.range k).map (fun t => pauliOp (f t) * layerKraus (C.layerAt t) r (yy t))).reverse.prod

lemma PP_zero (C : Circuit V) (f : ℕ → V → Pauli) (r : Record) (yy : ℕ → V → Fin 2) :
    PP C f r yy 0 = 1 := by simp [PP]

lemma PP_succ (C : Circuit V) (f : ℕ → V → Pauli) (r : Record) (yy : ℕ → V → Fin 2) (k : ℕ) :
    PP C f r yy (k + 1) = (pauliOp (f k) * layerKraus (C.layerAt k) r (yy k)) * PP C f r yy k := by
  simp [PP, List.range_succ, List.map_append, List.reverse_append]

lemma noisyKraus_eq_PP (C : Circuit V) (F : Fault C.depth V) (r : Record)
    (y : Fin C.depth → V → Fin 2) :
    C.noisyKraus F r y = PP C (fun t v => F.at t v) r
      (fun t v => if h : t < C.depth then y ⟨t, h⟩ v else 0) C.depth := by
  unfold Circuit.noisyKraus PP
  congr 2
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, Fault.at, dif_pos t.2]

/-! the last layer -/

lemma onQubit_pauli (q : V) (P : Pauli) : onQubit q P.mat = pauliOp (Function.update 0 q P) := by
  unfold onQubit pauliOp
  congr 1
  funext v
  by_cases hv : v = q
  · subst hv; simp
  · rw [Function.update_of_ne hv, Function.update_of_ne hv]
    simp [pmat_zero]

lemma isPh_of_unitary_smul1 (c : ℂ) (P : Pauli)
    (h : (c • P.mat) ∈ Matrix.unitaryGroup (Fin 2) ℂ) : IsPh c := by
  have h1 := (Matrix.mem_unitaryGroup_iff).mp h
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, smul_mul_smul, pmat_mul_ct] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
  unfold IsPh; rw [mul_comm]; exact h2

lemma smul_pauli_mul (a b : ℂ) (P Q : V → Pauli) :
    ∃ c, c = a * b * ∏ v, psgn (P v) (Q v) ∧ (a • pauliOp P) * (b • pauliOp Q) = c • pauliOp (P + Q) := by
  refine ⟨_, rfl, ?_⟩
  rw [smul_mul_smul, pauliOp_mul, smul_smul]

section Last
variable (C : Circuit V) (n : ℕ) (hC : C.IsCliffordCircuit)
  (hlast : ∀ g ∈ C.layerAt n, g.IsSinglePauli ∨ g.IsAdaptivePauli)
include hC hlast

lemma last_kraus (g : Gate V) (hg : g ∈ C.layerAt n) (hn : n < C.depth) (r : Record) (y : V → Fin 2) :
    ∃ c : ℂ, ∃ P : V → Pauli, IsPh c ∧ Gate.kraus r y g = c • pauliOp P := by
  have hwf := hC.1.1 n hn
  have hcl := hC.2 n g hg
  rcases hlast g hg with h | h
  · cases g with
    | idle q => exact ⟨1, 0, isPh_one, by simp [Gate.kraus, pauliOp_zero]⟩
    | u1 q U =>
      obtain ⟨P, c, hU⟩ := h
      have hgwf := hwf.2 _ hg
      simp only [Circuit.gateWF] at hgwf
      rw [hU] at hgwf
      refine ⟨c, Function.update 0 q P, isPh_of_unitary_smul1 c P hgwf, ?_⟩
      simp only [Gate.kraus, hU]
      rw [← onQubit_pauli]
      unfold onQubit
      rw [tensorOp_update_smul]
    | _ => simp [Gate.IsSinglePauli] at h
  · obtain ⟨hA, hcl'⟩ := h
    cases g with
    | ctrl S U =>
      obtain ⟨P, _, c, hc⟩ := hcl' r
      have hgwf := hwf.2 _ hg
      simp only [Circuit.gateWF] at hgwf
      refine ⟨c, P, ?_, by simpa [Gate.kraus] using hc⟩
      apply isPh_of_unitary_smul c P
      rw [← hc]
      have := (Matrix.mem_unitaryGroup_iff).mp (hgwf.1 r).1
      rwa [Matrix.star_eq_conjTranspose] at this
    | _ => simp [Gate.IsAdaptive] at hA

lemma last_layerKraus (hn : n < C.depth) (r : Record) (y : V → Fin 2) :
    ∃ c : ℂ, ∃ P : V → Pauli, IsPh c ∧ layerKraus (C.layerAt n) r y = c • pauliOp P := by
  have key : ∀ L : List (Gate V), (∀ g ∈ L, g ∈ C.layerAt n) →
      ∃ c : ℂ, ∃ P : V → Pauli, IsPh c ∧ layerKraus L r y = c • pauliOp P := by
    intro L
    induction L with
    | nil => intro _; exact ⟨1, 0, isPh_one, by simp [layerKraus, pauliOp_zero]⟩
    | cons g L ih =>
      intro hL
      obtain ⟨c1, P1, h1, e1⟩ := last_kraus C n hC hlast g (hL g List.mem_cons_self) hn r y
      obtain ⟨c2, P2, h2, e2⟩ := ih (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg'))
      obtain ⟨c, hc, e⟩ := smul_pauli_mul c1 c2 P1 P2
      refine ⟨c, P1 + P2, ?_, ?_⟩
      · rw [hc]; exact isPh_mul (isPh_mul h1 h2) (isPh_prod _ _ (fun v _ => isPh_psgn _ _))
      · have : layerKraus (g :: L) r y = Gate.kraus r y g * layerKraus L r y := by simp [layerKraus]
        rw [this, e1, e2, e]
  exact key _ (fun g hg => hg)

lemma last_no_prep (g : Gate V) (hg : g ∈ C.layerAt n) (q : V) : g ≠ Gate.prep q := by
  intro h; subst h
  rcases hlast _ hg with h | h
  · simp [Gate.IsSinglePauli] at h
  · simp [Gate.IsAdaptivePauli, Gate.IsAdaptive] at h

lemma last_no_meas (g : Gate V) (hg : g ∈ C.layerAt n) (q : V) (l : ℕ) : g ≠ Gate.meas q l := by
  intro h; subst h
  rcases hlast _ hg with h | h
  · simp [Gate.IsSinglePauli] at h
  · simp [Gate.IsAdaptivePauli, Gate.IsAdaptive] at h

lemma last_no_u2 (g : Gate V) (hg : g ∈ C.layerAt n) (q1 q2 : V) (U) : g ≠ Gate.u2 q1 q2 U := by
  intro h; subst h
  rcases hlast _ hg with h | h
  · simp [Gate.IsSinglePauli] at h
  · simp [Gate.IsAdaptivePauli, Gate.IsAdaptive] at h

end Last

lemma layerKraus_y_indep (L : List (Gate V)) (hL : ∀ g ∈ L, ∀ q, g ≠ Gate.prep q) (r : Record)
    (y y' : V → Fin 2) : layerKraus L r y = layerKraus L r y' := by
  induction L with
  | nil => rfl
  | cons g L ih =>
    have e : ∀ yy, layerKraus (g :: L) r yy = Gate.kraus r yy g * layerKraus L r yy := by
      intro yy; simp [layerKraus]
    rw [e, e, ih (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg'))]
    congr 1
    cases g with
    | prep q => exact absurd rfl (hL _ List.mem_cons_self q)
    | _ => rfl

lemma goodGate_of (C : Circuit V) (hC : C.IsCliffordCircuit) (t : ℕ) (ht : t < C.depth)
    (g : Gate V) (hg : g ∈ C.layerAt t) (x : Record) : GoodGate x g := by
  have hwf := (hC.1.1 t ht).2 g hg
  have hcl := hC.2 t g hg
  cases g with
  | u1 q U => exact hcl
  | u2 q1 q2 U => exact ⟨hwf.1, hcl⟩
  | ctrl S U => exact ⟨(hwf.1 x).1, hcl x⟩
  | _ => trivial

lemma conj_smul (c : ℂ) (hc : IsPh c) (K ρ : Op V) : conj (c • K) ρ = conj K ρ := by
  unfold conj
  rw [Matrix.conjTranspose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have : star c * c = 1 := hc
  rw [this, one_smul]

section Main
variable (C : Circuit V) (n : ℕ) (hD : C.depth = n + 1) (hC : C.IsCliffordCircuit)
  (hlast : ∀ g ∈ C.layerAt n, g.IsSinglePauli ∨ g.IsAdaptivePauli)
include hD hC hlast

lemma kraus_inner (f : ℕ → V → Pauli) (z : C.measLabels → Fin 2) (yy yy' : ℕ → V → Fin 2)
    (hyy' : ∀ t q, t < n → Gate.prep q ∈ C.layerAt t →
      yy' t q = yy t q + (frame C (C.extLabels z) t q).1) :
    ∀ k, k ≤ n → ∃ c, IsPh c ∧ PP C f (C.extLabels z) yy k =
      c • (pauliOp (frame C (C.extLabels z) k) * PP (newC C n) f (C.extLabels (phi C z)) yy' k) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨1, isPh_one, by simp [PP_zero, frame, pauliOp_zero]⟩
  | succ k ih =>
    intro hk
    obtain ⟨c1, h1, e1⟩ := ih (by omega)
    have hkD : k < C.depth := by omega
    obtain ⟨c2, h2, e2⟩ := push_layer (C.extLabels z) (C.extLabels (phi C z)) (yy k) (yy' k)
      (C.layerAt k) (frame C (C.extLabels z) k)
      (hC.1.1 k hkD).1.1 (fun g hg => goodGate_of C hC k hkD g hg _)
      (fun q l hq => phi_prop C hC.1.2 z k q l hq)
      (fun q hq => hyy' k q (by omega) hq)
    have hfr : frame C (C.extLabels z) (k + 1) =
        (C.layerAt k).foldr (pushGate (C.extLabels z)) (frame C (C.extLabels z) k) := rfl
    rw [← hfr] at e2
    obtain ⟨c3, h3, e3⟩ := pauliOp_comm (f k) (frame C (C.extLabels z) (k + 1))
    refine ⟨c1 * c2 * c3, isPh_mul (isPh_mul h1 h2) h3, ?_⟩
    rw [PP_succ, PP_succ, e1, newC_layerAt_lt C n k (by omega)]
    set LK := layerKraus (C.layerAt k) (C.extLabels z) (yy k)
    set LK' := layerKraus ((C.layerAt k).flatMap strip) (C.extLabels (phi C z)) (yy' k)
    set PP' := PP (newC C n) f (C.extLabels (phi C z)) yy' k
    calc pauliOp (f k) * LK * (c1 • (pauliOp (frame C (C.extLabels z) k) * PP'))
        = c1 • (pauliOp (f k) * ((LK * pauliOp (frame C (C.extLabels z) k)) * PP')) := by
          simp only [Matrix.mul_smul, Matrix.mul_assoc]
      _ = c1 • (pauliOp (f k) * ((c2 • (pauliOp (frame C (C.extLabels z) (k + 1)) * LK')) * PP')) := by
          rw [e2]
      _ = (c1 * c2) • ((pauliOp (f k) * pauliOp (frame C (C.extLabels z) (k + 1))) * (LK' * PP')) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = (c1 * c2) • ((c3 • (pauliOp (frame C (C.extLabels z) (k + 1)) * pauliOp (f k))) *
            (LK' * PP')) := by rw [e3]
      _ = (c1 * c2 * c3) • (pauliOp (frame C (C.extLabels z) (k + 1)) * (pauliOp (f k) * LK' * PP')) := by
          simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

lemma restrict_phi (z : C.measLabels → Fin 2) :
    (fun l : C.measLabels => C.extLabels (phi C z) l.1) = phi C z := by
  funext l
  exact extLabels_apply C _ l.1 l.2

lemma kraus_identity (f : ℕ → V → Pauli) (z : C.measLabels → Fin 2) (yy yy' : ℕ → V → Fin 2)
    (hyy' : ∀ t q, t < n → Gate.prep q ∈ C.layerAt t →
      yy' t q = yy t q + (frame C (C.extLabels z) t q).1) :
    ∃ c, IsPh c ∧ PP C f (C.extLabels z) yy (n + 1) =
      c • PP (newC C n) f (C.extLabels (phi C z)) yy' (n + 1) := by
  obtain ⟨c1, h1, e1⟩ := kraus_inner C n hD hC hlast f z yy yy' hyy' n le_rfl
  refine ⟨c1, h1, ?_⟩
  have hwf : ∀ t, ∀ g ∈ C.layerAt t, C.gateWF t g := by
    intro t g hg
    by_cases ht : t < C.depth
    · exact (hC.1.1 t ht).2 g hg
    · rw [layerAt_ge C t (by omega)] at hg; simp at hg
  have hW : Wop C n (C.extLabels (phi C z)) = Wfun C n z := by
    unfold Wop
    have hex : ∃ z0 : C.measLabels → Fin 2,
        (fun l : C.measLabels => C.extLabels (phi C z) l.1) = phi C z0 :=
      ⟨z, restrict_phi C n hD hC hlast z⟩
    rw [dif_pos hex]
    have hz : hex.choose = z :=
      phi_inj C hC.1.2 hwf (hex.choose_spec.symm.trans (restrict_phi C n hD hC hlast z))
    rw [hz]
  have hLK : layerKraus [Gate.ctrl Finset.univ (Wop C n)] (C.extLabels (phi C z)) (yy' n) =
      Wop C n (C.extLabels (phi C z)) := by simp [layerKraus, Gate.kraus]
  rw [PP_succ, PP_succ, e1, newC_layerAt_n, hLK, hW]
  unfold Wfun
  rw [layerKraus_y_indep (C.layerAt n) (fun g hg q => last_no_prep C n hC hlast g hg q) _ (yy n) 0]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

end Main

/-! structural properties of the new circuit -/

lemma strip_filterMap (L : List (Gate V)) :
    (L.flatMap strip).filterMap Gate.measLabel? = L.filterMap Gate.measLabel? := by
  induction L with
  | nil => rfl
  | cons g L ih =>
    rw [List.flatMap_cons, List.filterMap_append, ih]
    cases g with
    | ctrl S U =>
      simp only [strip, List.filterMap_map]
      have : List.filterMap (Gate.measLabel? ∘ Gate.idle) S.toList = [] := by
        rw [List.filterMap_eq_nil_iff]; intro a _; rfl
      rw [this, List.nil_append]
      rfl
    | _ => rfl

lemma strip_support (g g0 : Gate V) (h : g ∈ strip g0) : g.support ⊆ g0.support := by
  rcases mem_strip g g0 h with ⟨rfl, _⟩ | ⟨S, U, q, rfl, rfl, hq⟩
  · exact le_rfl
  · simp [Gate.support, hq]

lemma pairwise_strip (L : List (Gate V)) (hL : L.Pairwise (fun g h => Disjoint g.support h.support)) :
    (L.flatMap strip).Pairwise (fun g h => Disjoint g.support h.support) := by
  rw [List.pairwise_flatMap]
  constructor
  · intro a _
    cases a with
    | ctrl S U =>
      simp only [strip]
      rw [List.pairwise_map]
      refine List.Pairwise.imp ?_ S.nodup_toList
      intro a b hab
      simp [Gate.support, hab]
    | _ => simp [strip]
  · refine List.Pairwise.imp ?_ hL
    intro a b hab x hx y hy
    exact Finset.disjoint_of_subset_left (strip_support x a hx)
      (Finset.disjoint_of_subset_right (strip_support y b hy) hab)

lemma cover_strip (L : List (Gate V)) (hL : ∀ v, ∃ g ∈ L, v ∈ g.support) :
    ∀ v, ∃ g ∈ L.flatMap strip, v ∈ g.support := by
  intro v
  obtain ⟨g, hg, hv⟩ := hL v
  cases g with
  | ctrl S U =>
    refine ⟨Gate.idle v, List.mem_flatMap.mpr ⟨_, hg, ?_⟩, by simp [Gate.support]⟩
    simp only [strip, List.mem_map, Finset.mem_toList]
    exact ⟨v, hv, rfl⟩
  | _ => exact ⟨_, List.mem_flatMap.mpr ⟨_, hg, List.mem_singleton_self _⟩, hv⟩

section Struct
variable (C : Circuit V) (n : ℕ) (hD : C.depth = n + 1) (hC : C.IsCliffordCircuit)
  (hlast : ∀ g ∈ C.layerAt n, g.IsSinglePauli ∨ g.IsAdaptivePauli)
include hD hC hlast

lemma layers_eq : C.layers = (List.range (n + 1)).map C.layerAt := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range]; exact hD
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, Circuit.layerAt]
    rw [List.getD_eq_getElem _ _ h1]

lemma measLabelList_eq : (newC C n).measLabelList = C.measLabelList := by
  simp only [Circuit.measLabelList]
  rw [layers_eq C n hD hC hlast]
  simp only [newC, List.filterMap_flatten, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  simp only [List.mem_range] at ht
  simp only [Function.comp_apply, newLayer]
  split_ifs with h
  · exact strip_filterMap _
  · have htn : t = n := by omega
    subst htn
    rw [show List.filterMap Gate.measLabel? [Gate.ctrl Finset.univ (Wop C t)] = [] from rfl]
    symm
    rw [List.filterMap_eq_nil_iff]
    intro g hg
    cases g with
    | meas q l => exact absurd rfl (last_no_meas C t hC hlast _ hg q l)
    | _ => rfl

lemma measLabels_eq : (newC C n).measLabels = C.measLabels := by
  simp only [Circuit.measLabels, measLabelList_eq C n hD hC hlast]

lemma prep_iff (t : ℕ) (v : V) : Gate.prep v ∈ (newC C n).layerAt t ↔ Gate.prep v ∈ C.layerAt t := by
  rcases lt_trichotomy t n with h | rfl | h
  · rw [newC_layerAt_lt C n t h]
    exact mem_flatMap_strip_of_nonadaptive _ _ (by simp [Gate.IsAdaptive]) (by intro q; simp)
  · rw [newC_layerAt_n]
    simp only [List.mem_singleton]
    constructor
    · intro h; cases h
    · intro h; exact absurd rfl (last_no_prep C t hC hlast _ h v)
  · rw [newC_layerAt_gt C n t h, layerAt_ge C t (by omega)]

lemma u2_iff (t : ℕ) (q1 q2 : V) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Gate.u2 q1 q2 U ∈ (newC C n).layerAt t ↔ Gate.u2 q1 q2 U ∈ C.layerAt t := by
  rcases lt_trichotomy t n with h | rfl | h
  · rw [newC_layerAt_lt C n t h]
    exact mem_flatMap_strip_of_nonadaptive _ _ (by simp [Gate.IsAdaptive]) (by intro q; simp)
  · rw [newC_layerAt_n]
    simp only [List.mem_singleton]
    constructor
    · intro h; cases h
    · intro h; exact absurd rfl (last_no_u2 C t hC hlast _ h q1 q2 U)
  · rw [newC_layerAt_gt C n t h, layerAt_ge C t (by omega)]

lemma Wop_pauli (r : Record) : ∃ c : ℂ, ∃ P : V → Pauli, IsPh c ∧ Wop C n r = c • pauliOp P := by
  unfold Wop
  split_ifs with h
  · unfold Wfun
    obtain ⟨c, P, hc, e⟩ := last_layerKraus C n hC hlast (by omega)
      (C.extLabels h.choose) 0
    rw [e, Matrix.smul_mul, pauliOp_mul, smul_smul]
    exact ⟨_, _, isPh_mul hc (isPh_prod _ _ (fun v _ => isPh_psgn _ _)), rfl⟩
  · exact ⟨1, 0, isPh_one, by rw [pauliOp_zero, one_smul]⟩

lemma unitary_of_ph (c : ℂ) (P : V → Pauli) (hc : IsPh c) :
    c • pauliOp P ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    smul_mul_smul, pauliOp_mul_ct]
  have : c * star c = 1 := by unfold IsPh at hc; rw [mul_comm]; exact hc
  rw [this, one_smul]

lemma meas_lt (l : C.measLabels) : ∃ s q, s < n ∧ Gate.meas q l.1 ∈ C.layerAt s := by
  obtain ⟨s, q, h⟩ := (mem_measLabels C l.1).mp l.2
  refine ⟨s, q, ?_, h⟩
  by_contra hs
  rcases lt_or_eq_of_le (not_lt.mp hs) with h' | h'
  · rw [layerAt_ge C s (by omega)] at h; simp at h
  · rw [← h'] at h
    exact last_no_meas C n hC hlast _ h q l.1 rfl

lemma newC_clifford : (newC C n).IsCliffordCircuit := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t ht
    rw [newC_depth] at ht
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with h | h
    · rw [newC_layerAt_lt C n t h]
      have hp := hC.1.1 t (by omega)
      refine ⟨⟨pairwise_strip _ hp.1.1, cover_strip _ hp.1.2⟩, ?_⟩
      intro g hg
      obtain ⟨g0, hg0, hmem⟩ := List.mem_flatMap.mp hg
      rcases mem_strip g g0 hmem with ⟨rfl, hna⟩ | ⟨S, U, q, _, rfl, _⟩
      · have := hp.2 g hg0
        cases g with
        | ctrl S U => exact absurd trivial hna
        | _ => exact this
      · trivial
    · rw [h, newC_layerAt_n]
      refine ⟨⟨List.pairwise_singleton _ _,
        fun v => ⟨_, List.mem_singleton_self _, Finset.mem_univ v⟩⟩, ?_⟩
      intro g hg
      rw [List.mem_singleton] at hg
      subst hg
      refine ⟨fun x => ⟨?_, ?_⟩, ?_⟩
      · obtain ⟨c, P, hc, e⟩ := Wop_pauli C n hD hC hlast x
        rw [e]; exact unitary_of_ph C n hD hC hlast c P hc
      · refine ⟨fun a b => Wop C n x (fun v => a ⟨v, Finset.mem_univ v⟩)
          (fun v => b ⟨v, Finset.mem_univ v⟩), fun i j => ?_⟩
        simp
      · intro x y hxy
        have : (fun l : C.measLabels => x l.1) = (fun l => y l.1) := by
          funext l
          apply hxy
          obtain ⟨s, q, hs, hm⟩ := meas_lt C n hD hC hlast l
          rw [mem_labelsBefore]
          refine ⟨s, q, hs, ?_⟩
          rw [newC_layerAt_lt C n s hs]
          exact (mem_flatMap_strip_of_nonadaptive _ _ (by simp [Gate.IsAdaptive])
            (by intro q'; simp)).mpr hm
        unfold Wop
        simp only [this]
  · rw [measLabelList_eq C n hD hC hlast]; exact hC.1.2
  · intro t g hg
    rcases lt_trichotomy t n with h | h | h
    · rw [newC_layerAt_lt C n t h] at hg
      obtain ⟨g0, hg0, hmem⟩ := List.mem_flatMap.mp hg
      rcases mem_strip g g0 hmem with ⟨rfl, hna⟩ | ⟨S, U, q, _, rfl, _⟩
      · exact hC.2 t g hg0
      · trivial
    · rw [h, newC_layerAt_n, List.mem_singleton] at hg
      subst hg
      intro x
      obtain ⟨c, P, hc, e⟩ := Wop_pauli C n hD hC hlast x
      exact ⟨P, fun v hv => absurd (Finset.mem_univ v) hv, c, e⟩
    · rw [newC_layerAt_gt C n t h] at hg; simp at hg

lemma newC_nonadaptive : ∀ t, t + 1 < (newC C n).depth → ∀ g ∈ (newC C n).layerAt t, ¬ g.IsAdaptive := by
  intro t ht g hg
  rw [newC_depth] at ht
  rw [newC_layerAt_lt C n t (by omega)] at hg
  obtain ⟨g0, hg0, hmem⟩ := List.mem_flatMap.mp hg
  rcases mem_strip g g0 hmem with ⟨rfl, hna⟩ | ⟨S, U, q, _, rfl, _⟩
  · exact hna
  · simp [Gate.IsAdaptive]

lemma newC_edges : (newC C n).interactionEdges = C.interactionEdges := by
  ext e
  simp only [Circuit.interactionEdges, Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, q1, q2, U, hm, rfl⟩
    exact ⟨t, q1, q2, U, (u2_iff C n hD hC hlast t q1 q2 U).mp hm, rfl⟩
  · rintro ⟨t, q1, q2, U, hm, rfl⟩
    exact ⟨t, q1, q2, U, (u2_iff C n hD hC hlast t q1 q2 U).mpr hm, rfl⟩

end Struct

section Chan
variable (C : Circuit V) (n : ℕ) (hD : C.depth = n + 1) (hC : C.IsCliffordCircuit)
  (hlast : ∀ g ∈ C.layerAt n, g.IsSinglePauli ∨ g.IsAdaptivePauli)
include hD hC hlast

lemma hdep : (newC C n).depth = C.depth := by rw [newC_depth, hD]

theorem channel_eq (F' : Fault (newC C n).depth V) :
    C.noisyChannel (fun t v => F' (Fin.cast (hdep C n hD hC hlast).symm t) v) =
      (newC C n).noisyChannel F' := by
  classical
  have hwf : ∀ t, ∀ g ∈ C.layerAt t, C.gateWF t g := by
    intro t g hg
    by_cases ht : t < C.depth
    · exact (hC.1.1 t ht).2 g hg
    · rw [layerAt_ge C t (by omega)] at hg; simp at hg
  have hML := measLabels_eq C n hD hC hlast
  have hdp := hdep C n hD hC hlast
  set F : Fault C.depth V := fun t v => F' (Fin.cast hdp.symm t) v with hF
  let Φ : (C.measLabels → Fin 2) → ((newC C n).measLabels → Fin 2) :=
    fun z l' => phi C z ⟨l'.1, by rw [← hML]; exact l'.2⟩
  have hΦinj : Function.Injective Φ := by
    intro z z' h
    apply phi_inj C hC.1.2 hwf
    funext l
    have := congrFun h ⟨l.1, by rw [hML]; exact l.2⟩
    exact this
  have hΦ : Function.Bijective Φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hΦinj, ?_⟩
    simp only [Fintype.card_fun, Fintype.card_coe, hML]
  let Ψ : (C.measLabels → Fin 2) → (Fin C.depth → V → Fin 2) → (Fin (newC C n).depth → V → Fin 2) :=
    fun z y t' v => psi C z y (Fin.cast hdp t') v
  have hΨ : ∀ z, Function.Bijective (Ψ z) := by
    intro z
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · intro y1 y2 h
      have h' : psi C z y1 = psi C z y2 := by
        funext t v
        have := congrFun (congrFun h (Fin.cast hdp.symm t)) v
        simpa [Ψ] using this
      rw [← psi_invol C z y1, h', psi_invol]
    · simp only [Fintype.card_fun, Fintype.card_fin, hdp]
  have hext : ∀ z, (newC C n).extLabels (Φ z) = C.extLabels (phi C z) := by
    intro z
    funext l
    simp only [Circuit.extLabels]
    by_cases hl : l ∈ C.measLabels
    · have hl' : l ∈ (newC C n).measLabels := by rw [hML]; exact hl
      rw [dif_pos hl, dif_pos hl']
    · have hl' : l ∉ (newC C n).measLabels := by rw [hML]; exact hl
      rw [dif_neg hl, dif_neg hl']
  have hfat : (fun t v => F'.at t v) = (fun t v => F.at t v) := by
    funext t v
    simp only [Fault.at]
    by_cases ht : t < C.depth
    · have ht' : t < (newC C n).depth := by rw [hdp]; exact ht
      rw [dif_pos ht, dif_pos ht']
      simp only [hF, Fin.cast_mk]
    · have ht' : ¬ t < (newC C n).depth := by rw [hdp]; exact ht
      rw [dif_neg ht, dif_neg ht']
  have hprep : ∀ (t : ℕ) (v : V), (newC C n).IsPrepAt t v ↔ C.IsPrepAt t v := by
    intro t v
    exact prep_iff C n hD hC hlast t v
  funext ρ
  unfold Circuit.noisyChannel Circuit.noisyBranch
  rw [← hΦ.sum_comp]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [← (hΨ z).sum_comp]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hpsi : ∀ (t : Fin C.depth) (v : V), ¬ C.IsPrepAt t v → psi C z y t v = y t v := by
    intro t v ht
    simp only [psi, if_neg ht, add_zero]
  have hK : conj (C.noisyKraus F (C.extLabels z) y) ρ =
      conj ((newC C n).noisyKraus F' ((newC C n).extLabels (Φ z)) (Ψ z y)) ρ := by
    rw [noisyKraus_eq_PP, noisyKraus_eq_PP, hfat, hext]
    set yyC : ℕ → V → Fin 2 := fun t v => if h : t < C.depth then y ⟨t, h⟩ v else 0 with hyyC
    set yyN : ℕ → V → Fin 2 := fun t v => if h : t < (newC C n).depth then Ψ z y ⟨t, h⟩ v else 0
      with hyyN
    have hyy' : ∀ t q, t < n → Gate.prep q ∈ C.layerAt t →
        yyN t q = yyC t q + (frame C (C.extLabels z) t q).1 := by
      intro t q ht hq
      have h1 : t < C.depth := by omega
      have h2 : t < (newC C n).depth := by rw [hdp]; exact h1
      simp only [hyyN, hyyC, dif_pos h1, dif_pos h2, Ψ, psi, Fin.cast_mk]
      rw [if_pos (show C.IsPrepAt t q from hq)]
    obtain ⟨c, hc, e⟩ := kraus_identity C n hD hC hlast (fun t v => F.at t v) z yyC yyN hyy'
    rw [congrArg (PP C (fun t v => F.at t v) (C.extLabels z) yyC) hD,
      congrArg (PP (newC C n) (fun t v => F.at t v) (C.extLabels (phi C z)) yyN) (newC_depth C n), e,
      conj_smul c hc]
  split_ifs with h1 h2 h2
  · exact hK
  · exfalso
    push_neg at h2
    obtain ⟨t', v, hne, hnp⟩ := h2
    have hnp' : ¬ C.IsPrepAt (Fin.cast hdp t') v := by
      rw [← hprep]; simpa using hnp
    apply hnp'
    apply h1
    rw [← hpsi _ _ hnp']
    exact hne
  · exfalso
    push_neg at h1
    obtain ⟨t, v, hne, hnp⟩ := h1
    have := h2 (Fin.cast hdp.symm t) v (by
      show psi C z y (Fin.cast hdp (Fin.cast hdp.symm t)) v ≠ 0
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      rw [hpsi t v hnp]; exact hne)
    rw [hprep] at this
    exact hnp (by simpa using this)
  · rfl

end Chan

end F511

namespace F523
open F511

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma restrict_refl (Φ : Op V → Op V) : restrictChannel (Function.Embedding.refl V) Φ = Φ := by
  funext ρ
  simp only [restrictChannel]
  have hemb : embedState (Function.Embedding.refl V) ρ = ρ := by
    ext i j
    simp only [embedState, Matrix.of_apply, Function.Embedding.refl_apply]
    rw [if_pos]
    intro v hv
    exact absurd rfl (hv v)
  rw [hemb]
  ext a b
  simp only [ptraceTo, Matrix.of_apply, Function.Embedding.refl_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [if_pos ⟨rfl, rfl, fun v hv => absurd rfl (hv v)⟩]
    · intro j _ hj
      rw [if_neg]
      rintro ⟨_, h2, _⟩
      exact hj (funext fun w => congrFun h2 w)
    · simp
  · intro i _ hi
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [if_neg]
    rintro ⟨h1, _, _⟩
    exact hi (funext fun w => congrFun h1 w)
  · simp

lemma ls_cast {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) {D D' : ℕ} (h : D' = D)
    (F' : Ω → Fault D' V) (p : ℝ) (hF : IsLocalStochastic μ F' p) :
    IsLocalStochastic μ (fun ω t v => F' ω (Fin.cast h.symm t) v) p := by
  refine ⟨?_, ?_⟩
  · have hg : Measurable (fun (f : Fault D' V) (t : Fin D) => f (Fin.cast h.symm t)) :=
      measurable_pi_lambda _ (fun t => measurable_pi_apply (Fin.cast h.symm t))
    exact hg.comp hF.1
  · intro W
    let e : Fin D × V ↪ Fin D' × V := ⟨fun tv => (Fin.cast h.symm tv.1, tv.2), by
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (Fin.cast_injective _ hab.1) hab.2⟩
    have hset : {ω | W ⊆ Fault.supp (D := D) (fun t v => F' ω (Fin.cast h.symm t) v)} =
        {ω | W.map e ⊆ (F' ω).supp} := by
      ext ω
      simp only [Set.mem_setOf_eq, Fault.supp, Finset.subset_iff, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro hW _ ⟨tv, htv, rfl⟩
        exact hW htv
      · intro hW tv htv
        exact hW ⟨tv, htv, rfl⟩
    rw [hset]
    have := hF.2 (W.map e)
    rwa [Finset.card_map] at this

end F523

open F511 F523 in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (C : Circuit V)
    (hC : C.IsCliffordCircuit)
    (hlast : ∀ g ∈ C.layerAt (C.depth - 1), g.IsSinglePauli ∨ g.IsAdaptivePauli) :
    ∃ C' : Circuit V, C'.IsCliffordCircuit ∧ C'.depth = C.depth ∧
      C'.interactionEdges = C.interactionEdges ∧
      (∀ t, t + 1 < C'.depth → ∀ g ∈ C'.layerAt t, ¬ g.IsAdaptive) ∧ Gtrsim 1 1 C' C := by
  have hmain : ∃ C' : Circuit V, C'.IsCliffordCircuit ∧ ∃ hdep : C'.depth = C.depth,
      C'.interactionEdges = C.interactionEdges ∧
      (∀ t, t + 1 < C'.depth → ∀ g ∈ C'.layerAt t, ¬ g.IsAdaptive) ∧
      ∀ F' : Fault C'.depth V,
        C.noisyChannel (fun t v => F' (Fin.cast hdep.symm t) v) = C'.noisyChannel F' := by
    rcases Nat.eq_zero_or_pos C.depth with h0 | hpos
    · exact ⟨C, hC, rfl, rfl, fun t ht => by omega, fun F' => rfl⟩
    · obtain ⟨n, hD⟩ : ∃ n, C.depth = n + 1 := ⟨C.depth - 1, by omega⟩
      have hlast' : ∀ g ∈ C.layerAt n, g.IsSinglePauli ∨ g.IsAdaptivePauli := by
        have : C.depth - 1 = n := by omega
        rw [this] at hlast; exact hlast
      exact ⟨newC C n, newC_clifford C n hD hC hlast', hdep C n hD hC hlast',
        newC_edges C n hD hC hlast', newC_nonadaptive C n hD hC hlast',
        fun F' => channel_eq C n hD hC hlast' F'⟩
  obtain ⟨C', hC', hdep, hedge, hna, hch⟩ := hmain
  refine ⟨C', hC', hdep, hedge, hna, one_pos, one_pos, ?_⟩
  intro Ω _ μ _ p hp0 hp1 F' hF'
  refine ⟨fun ω t v => F' ω (Fin.cast hdep.symm t) v, ?_, ?_⟩
  · rw [one_mul, Real.rpow_one]
    exact ls_cast μ hdep F' p hF'
  · intro ω
    rw [restrict_refl]
    exact hch (F' ω)
