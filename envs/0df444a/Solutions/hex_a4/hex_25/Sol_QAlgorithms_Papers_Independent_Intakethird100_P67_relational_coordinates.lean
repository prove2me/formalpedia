-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P67.relational_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:59:26.111814+00:00
-- url     : https://prove2.me/submissions/2603d65e-1dcb-4210-bc66-e609fd8908d0

import Definitions.hex_c6.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P67

noncomputable section

open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

open MeasureTheory Filter

open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P67

theorem rc_act_apply {X : Type*} [Fintype X] (A : Matrix X X ℂ) (x : EuclideanSpace ℂ X) (i : X) :
    act A x i = ∑ j, A i j * x j := by
  simp [act, Matrix.mulVec, dotProduct]

theorem rc_act_mul {X : Type*} [Fintype X] (A B : Matrix X X ℂ) (x : EuclideanSpace ℂ X) :
    act (A * B) x = act A (act B x) := by
  simp [act, Matrix.mulVec_mulVec]

theorem rc_sum_update {T : ℕ} (z : Qubits T) (j : Fin T) (F : Qubits T → ℂ) :
    ∑ z' : Qubits T, (if ∀ l, l ≠ j → z l = z' l then F z' else 0) =
      ∑ b : Bool, F (Function.update z j b) := by
  rw [Fintype.sum_eq_add (Function.update z j false) (Function.update z j true)]
  · simp only [Fintype.sum_bool]
    rw [if_pos, if_pos]
    · ring
    · intro l hl; simp [Function.update_of_ne hl]
    · intro l hl; simp [Function.update_of_ne hl]
  · intro h
    have := congrFun h j
    simp at this
  · intro z' ⟨h1, h2⟩
    rw [if_neg]
    intro hc
    have hz : z' = Function.update z j (z' j) := by
      funext l
      by_cases hl : l = j
      · subst hl; simp
      · simp [Function.update_of_ne hl, hc l hl]
    cases hb : z' j
    · exact h1 (hb ▸ hz)
    · exact h2 (hb ▸ hz)

theorem rc_onAncilla_tensor {I : Type*} [Fintype I] [DecidableEq I] {T : ℕ}
    (V : Matrix (I × Bool) (I × Bool) ℂ) (j : Fin T) (v : EuclideanSpace ℂ I)
    (f G : Qubits T → ℂ) (hf : ∀ z, f z = minusVector (z j) * G z)
    (hG : ∀ z b, G (Function.update z j b) = G z) (i : I) (z : Qubits T) :
    act (onAncilla V j) (tensorVec v (WithLp.toLp 2 f)) (i, z) =
      G z * act V (tensorVec v minusVector) (i, z j) := by
  rw [rc_act_apply, rc_act_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [onAncilla, tensorVec, ite_mul, zero_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [rc_sum_update]
  simp only [Function.update_self, hf, hG, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem rc_act_sc {I : Type*} [Fintype I] [DecidableEq I] (V : Matrix I I ℂ)
    (x : EuclideanSpace ℂ (I × Bool)) (i : I) (b : Bool) :
    act (systemControlled V) x (i, b) = if b then ∑ j, V i j * x (j, true) else x (i, false) := by
  rw [rc_act_apply, Fintype.sum_prod_type]
  cases b <;> simp [systemControlled, QAlgorithms.controlled, Matrix.one_apply]

theorem rc_act_H {I : Type*} [Fintype I] [DecidableEq I]
    (x : EuclideanSpace ℂ (I × Bool)) (i : I) (b : Bool) :
    act (Matrix.kronecker (1 : Matrix I I ℂ) hadamard) x (i, b) =
      ((Real.sqrt 2)⁻¹ : ℂ) * x (i, false) +
        (if b then -((Real.sqrt 2)⁻¹ : ℂ) else ((Real.sqrt 2)⁻¹ : ℂ)) * x (i, true) := by
  rw [rc_act_apply, Fintype.sum_prod_type]
  cases b <;> simp [hadamard, Matrix.one_apply, ite_mul, Finset.sum_add_distrib] <;> ring

theorem rc_s_sq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

theorem rc_erasure_step {I K : Type*} [Fintype I] [DecidableEq I]
    (phi : K → EuclideanSpace ℂ I) (a k : K) (v : EuclideanSpace ℂ I) (i : I) (b : Bool) :
    act (erasureGate phi a k) (tensorVec v minusVector) (i, b) =
      if b then act (sampleReflection (phi k) * (1 - pureDensity (phi a))) v i
      else inner ℂ (phi a) v * phi a i := by
  have hP : ∀ l, ∑ j, pureDensity (phi a) l j * v j = phi a l * inner ℂ (phi a) v := by
    intro l
    simp [pureDensity, PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∀ l c, act (Matrix.kronecker (1 : Matrix I I ℂ) hadamard *
      systemControlled (sampleReflection (phi a))) (tensorVec v minusVector) (l, c) =
      if c then v l - phi a l * inner ℂ (phi a) v else phi a l * inner ℂ (phi a) v := by
    intro l c
    rw [rc_act_mul, rc_act_H, rc_act_sc, rc_act_sc]
    simp only [if_true, if_false, Bool.false_eq_true, sampleReflection, tensorVec, minusVector]
    have hR : ∑ j, ((1 : Matrix I I ℂ) - 2 • pureDensity (phi a)) l j * (v j * -((Real.sqrt 2)⁻¹ : ℂ)) =
        -((Real.sqrt 2)⁻¹ : ℂ) * (v l - 2 * (phi a l * inner ℂ (phi a) v)) := by
      rw [← hP]
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, sub_mul,
        ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by simp only [nsmul_eq_mul]; push_cast; ring
    rw [hR]
    cases c <;> simp only [if_true, if_false, Bool.false_eq_true]
    · linear_combination (2 * (phi a l * inner ℂ (phi a) v)) * rc_s_sq
    · linear_combination (2 * v l - 2 * (phi a l * inner ℂ (phi a) v)) * rc_s_sq
  have h1P : ∀ l, act (1 - pureDensity (phi a)) v l = v l - phi a l * inner ℂ (phi a) v := by
    intro l
    rw [rc_act_apply, ← hP]
    simp [Matrix.sub_apply, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib]
  rw [erasureGate, Matrix.mul_assoc, rc_act_mul, rc_act_sc]
  cases b
  · simp only [Bool.false_eq_true, if_false, h2]; ring
  · simp only [if_true, h2]
    rw [rc_act_mul, rc_act_apply]
    simp only [h1P]

theorem rc_act_oneSubP {I : Type*} [Fintype I] [DecidableEq I] (u v : EuclideanSpace ℂ I) (l : I) :
    act (1 - pureDensity u) v l = v l - u l * inner ℂ u v := by
  rw [rc_act_apply]
  simp [Matrix.sub_apply, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib, pureDensity,
    PiLp.inner_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem rc_erasure_anchor {I K : Type*} [Fintype I] [DecidableEq I]
    (phi : K → EuclideanSpace ℂ I) (a k : K) (ha : IsState (phi a)) (i : I) (b : Bool) :
    act (erasureGate phi a k) (tensorVec (phi a) minusVector) (i, b) =
      if b then 0 else phi a i := by
  have h1 : inner ℂ (phi a) (phi a) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, show ‖phi a‖ = 1 from ha]; simp
  rw [rc_erasure_step]
  cases b
  · simp only [Bool.false_eq_true, if_false, h1, one_mul]
  · have h0 : act (1 - pureDensity (phi a)) (phi a) = 0 := by
      ext l; rw [rc_act_oneSubP, h1]; simp
    simp only [if_true]
    rw [rc_act_mul, h0]
    simp [act]

theorem rc_act_add {X : Type*} [Fintype X] (A : Matrix X X ℂ) (x y : EuclideanSpace ℂ X) :
    act A (x + y) = act A x + act A y := by
  simp [act, Matrix.mulVec_add]

theorem rc_act_smul {X : Type*} [Fintype X] (A : Matrix X X ℂ) (c : ℂ) (x : EuclideanSpace ℂ X) :
    act A (c • x) = c • act A x := by
  simp [act, Matrix.mulVec_smul]

theorem rc_act_sum {X : Type*} [Fintype X] (A : Matrix X X ℂ) (S : Finset ℕ)
    (x : ℕ → EuclideanSpace ℂ X) :
    act A (∑ t ∈ S, x t) = ∑ t ∈ S, act A (x t) := by
  induction S using Finset.induction_on with
  | empty => simp [act]
  | insert t S ht ih => rw [Finset.sum_insert ht, Finset.sum_insert ht, rc_act_add, ih]

/-- Ancilla profile after `s` rounds: unary word of length `t` on the first `s` ancillas. -/
def rcG (T s t : ℕ) (z : Qubits T) : ℂ :=
  ∏ j : Fin T, if (j : ℕ) < s then (if z j = decide ((j : ℕ) < t) then 1 else 0) else minusVector (z j)

def rcH (T s t : ℕ) (hs : s < T) (z : Qubits T) : ℂ :=
  ∏ j ∈ Finset.univ.erase (⟨s, hs⟩ : Fin T),
    if (j : ℕ) < s then (if z j = decide ((j : ℕ) < t) then 1 else 0) else minusVector (z j)

theorem rcG_split (T s t : ℕ) (hs : s < T) (z : Qubits T) :
    rcG T s t z = minusVector (z ⟨s, hs⟩) * rcH T s t hs z := by
  rw [rcG, rcH, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨s, hs⟩ : Fin T))]
  simp

theorem rcG_succ (T s t : ℕ) (hs : s < T) (z : Qubits T) :
    rcG T (s + 1) t z = (if z ⟨s, hs⟩ = decide (s < t) then 1 else 0) * rcH T s t hs z := by
  rw [rcG, rcH, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨s, hs⟩ : Fin T))]
  simp only [lt_add_one, if_true]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' : (j : ℕ) ≠ s := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
  have : (j : ℕ) < s + 1 ↔ (j : ℕ) < s := by omega
  simp only [this]

theorem rcH_update (T s t : ℕ) (hs : s < T) (z : Qubits T) (b : Bool) :
    rcH T s t hs (Function.update z ⟨s, hs⟩ b) = rcH T s t hs z := by
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem rcH_last (T s : ℕ) (hs : s < T) (z : Qubits T) :
    rcH T s (s + 1) hs z = rcH T s s hs z := by
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs with h1 <;> simp_all <;> omega

theorem rcG_zero (T : ℕ) (z : Qubits T) : rcG T 0 0 z = minusRegister T z := by
  simp [rcG, minusRegister, minusVector]

theorem rcG_full (T t : ℕ) (z : Qubits T) : rcG T T t z = ket (unaryWord T t) z := by
  simp only [rcG, Fin.is_lt, if_true, Finset.prod_boole, ket, EuclideanSpace.single_apply,
    Finset.mem_univ, true_implies]
  congr 1
  exact propext ⟨fun h => funext h, fun h j => congrFun h j⟩

theorem rc_take_succ {α : Type*} {T : ℕ} (f : Fin T → α) (s : ℕ) (hs : s < T) :
    (List.ofFn f).take (s + 1) = (List.ofFn f).take s ++ [f ⟨s, hs⟩] := by
  rw [List.take_succ]
  simp [List.getElem?_ofFn, hs]

theorem rc_pre_succ {X : Type*} [Fintype X] [DecidableEq X] {T : ℕ} (g : Fin T → Matrix X X ℂ)
    (s : ℕ) (hs : s < T) :
    ((List.ofFn g).take (s + 1)).foldl (fun V G => G * V) 1 =
      g ⟨s, hs⟩ * ((List.ofFn g).take s).foldl (fun V G => G * V) 1 := by
  rw [rc_take_succ g s hs, List.foldl_append]
  rfl

theorem rc_residual_succ {I K : Type*} [Fintype I] [DecidableEq I] {T : ℕ}
    (phi : K → EuclideanSpace ℂ I) (a : K) (psi : EuclideanSpace ℂ I) (h : Fin T → K)
    (s : ℕ) (hs : s < T) :
    residual phi a psi ((List.ofFn h).take (s + 1)) =
      act (sampleReflection (phi (h ⟨s, hs⟩)) * (1 - pureDensity (phi a)))
        (residual phi a psi ((List.ofFn h).take s)) := by
  rw [QAlgorithms.Papers.Independent.Intakethird100.P67.residual, rc_take_succ h s hs, List.foldl_append]
  rfl

theorem rc_main {I K : Type*} [Fintype I] [DecidableEq I]
    (phi : K → EuclideanSpace ℂ I) (a : K) (ha : IsState (phi a)) (T : ℕ) (h : Fin T → K)
    (psi : EuclideanSpace ℂ I) (s : ℕ) (hs : s ≤ T) :
    act ((List.ofFn fun j : Fin T => onAncilla (erasureGate phi a (h j)) j).take s |>.foldl
        (fun V G => G * V) 1) (tensorVec psi (minusRegister T)) =
      (∑ t ∈ Finset.range s, inner ℂ (phi a) (residual phi a psi ((List.ofFn h).take t)) •
        tensorVec (phi a) (WithLp.toLp 2 (rcG T s t))) +
      tensorVec (residual phi a psi ((List.ofFn h).take s)) (WithLp.toLp 2 (rcG T s s)) := by
  induction s with
  | zero =>
    ext ⟨i, z⟩
    simp [tensorVec, rcG_zero, QAlgorithms.Papers.Independent.Intakethird100.P67.residual, act]
  | succ s ih =>
    have hs' : s < T := by omega
    rw [rc_pre_succ _ s hs', rc_act_mul, ih (by omega), rc_act_add, rc_act_sum]
    ext ⟨i, z⟩
    simp only [rc_act_smul, WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [rc_onAncilla_tensor _ _ _ _ (rcH T s s hs') (rcG_split T s s hs') (rcH_update T s s hs')]
    rw [Finset.sum_congr rfl fun t _ => by
      rw [rc_onAncilla_tensor _ _ _ _ (rcH T s t hs') (rcG_split T s t hs') (rcH_update T s t hs'),
        rc_erasure_anchor _ _ _ ha]]
    rw [rc_erasure_step, Finset.sum_range_succ, rc_residual_succ phi a psi h s hs']
    simp only [tensorVec, rcG_succ T s _ hs', rcH_last]
    have hd : ∀ x ∈ Finset.range s, decide (s < x) = false := fun x hx => by
      simp only [Finset.mem_range] at hx; simp; omega
    conv_rhs => rw [Finset.sum_congr rfl fun x hx => by rw [hd x hx]]
    by_cases hb : z ⟨s, hs'⟩ = true
    · simp [hb]
      ring
    · simp only [Bool.not_eq_true] at hb
      simp [hb]
      congr 1
      · exact Finset.sum_congr rfl fun x _ => by ring
      · ring

theorem rc_inner_act {I : Type*} [Fintype I] [DecidableEq I] (U : Matrix I I ℂ) (hU : Uᴴ * U = 1)
    (x y : EuclideanSpace ℂ I) : inner ℂ (act U x) (act U y) = inner ℂ x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [act, WithLp.ofLp_toLp, Matrix.star_mulVec]
  rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec,
    dotProduct_comm]

theorem rc_pureDensity_act {I : Type*} [Fintype I] [DecidableEq I] (U : Matrix I I ℂ)
    (phi : EuclideanSpace ℂ I) :
    pureDensity (act U phi) = U * pureDensity phi * Uᴴ := by
  ext a b
  simp [pureDensity, act, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum, Matrix.conjTranspose_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem rc_step_cov {I : Type*} [Fintype I] [DecidableEq I] (U : Matrix I I ℂ) (hU : Uᴴ * U = 1)
    (u w : EuclideanSpace ℂ I) :
    (sampleReflection (act U u) * (1 - pureDensity (act U w))) * U =
      U * (sampleReflection u * (1 - pureDensity w)) := by
  have hX : ∀ P : Matrix I I ℂ, U * P * Uᴴ * U = U * P := fun P => by
    rw [Matrix.mul_assoc, hU, Matrix.mul_one]
  simp only [sampleReflection, rc_pureDensity_act]
  simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm,
    Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc, hX]

theorem rc_residual_cov {I K : Type*} [Fintype I] [DecidableEq I] (U : Matrix I I ℂ)
    (hU : Uᴴ * U = 1) (phi : K → EuclideanSpace ℂ I) (a : K) (l : List K) :
    ∀ psi : EuclideanSpace ℂ I,
      QAlgorithms.Papers.Independent.Intakethird100.P67.residual (fun k => act U (phi k)) a
        (act U psi) l =
      act U (QAlgorithms.Papers.Independent.Intakethird100.P67.residual phi a psi l) := by
  induction l with
  | nil => intro psi; rfl
  | cons k l ih =>
    intro psi
    simp only [QAlgorithms.Papers.Independent.Intakethird100.P67.residual, List.foldl_cons] at ih ⊢
    rw [← rc_act_mul, rc_step_cov U hU, rc_act_mul, ih]

universe u_1 u_3 in
theorem solution {I : Type u_1} {K : Type u_3} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (phi : K → EuclideanSpace ℂ I) (a : K)
    (hphi : ∀ k, IsState (phi k)) (T : ℕ) (h : Fin T → K)
    (psi : EuclideanSpace ℂ I) (hpsi : IsState psi) :
    act (QAlgorithms.Papers.Independent.Intakethird100.P67.historyUnitary (erasureGate phi a) h)
        (tensorVec psi (minusRegister T)) =
      coordinateExpansion phi a h psi ∧
    (∀ (U : Matrix.unitaryGroup I ℂ) (t : ℕ),
      inner ℂ (act (U : Matrix I I ℂ) (phi a))
        (QAlgorithms.Papers.Independent.Intakethird100.P67.residual
          (fun k => act (U : Matrix I I ℂ) (phi k)) a (act (U : Matrix I I ℂ) psi)
          ((List.ofFn h).take t)) =
      inner ℂ (phi a)
        (QAlgorithms.Papers.Independent.Intakethird100.P67.residual phi a psi
          ((List.ofFn h).take t))) := by
  refine ⟨?_, fun U t => ?_⟩
  · have hm := rc_main phi a (hphi a) T h psi T le_rfl
    have hlen : (List.ofFn fun j : Fin T => onAncilla (erasureGate phi a (h j)) j).take T =
        List.ofFn fun j : Fin T => onAncilla (erasureGate phi a (h j)) j := by
      rw [List.take_of_length_le (by simp)]
    have hlen' : (List.ofFn h).take T = List.ofFn h := by
      rw [List.take_of_length_le (by simp)]
    rw [hlen, hlen'] at hm
    rw [QAlgorithms.Papers.Independent.Intakethird100.P67.historyUnitary, hm,
      coordinateExpansion, Finset.sum_range (fun t => _ • tensorVec (phi a) (WithLp.toLp 2 (rcG T T t)))]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      congr 2
      ext z
      exact rcG_full T t z
    · congr 1
      ext z
      exact rcG_full T T z
  · have hU : (U : Matrix I I ℂ)ᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    rw [rc_residual_cov _ hU, rc_inner_act _ hU]
