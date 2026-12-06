-- Prove2me | solution 1 for TeleportGates.Ck.gate_teleportation_clifford_hierarchy
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T18:03:27.03237+00:00
-- url     : https://prove2.me/submissions/510dfd61-a7c5-4845-9fe1-6eac96b51292

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_16.hex_4d.Def_QAlgorithms_Defs_QECC
import Definitions.hex_9d.hex_ea.Def_TeleportGates_Ck_bellVec
import Definitions.hex_71.hex_9d.Def_TeleportGates_Ck_eprState
import Definitions.hex_3e.hex_a3.Def_TeleportGates_Ck_gateResource
import Definitions.hex_c4.hex_78.Def_TeleportGates_Ck_teleportOutput
import Definitions.hex_69.hex_8e.Def_TeleportGates_Ck_pauliFrame
import Definitions.hex_9e.hex_c6.Def_TeleportGates_Ck_cliffordLevel
import Theorems.hex_58.hex_a1.Thm_TeleportGates_Ck_pauliFrame_mem_pauliGroup

open QAlgorithms TeleportGates.Ck

namespace TeleportCliffordAux
lemma sqrt2_inv_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

lemma one_entry (x z u v : Bool) :
    star (bell1 x z (u, v)) * epr1 (v, v) =
      (1 / 2 : ℂ) * ((if x then pauliX else 1) * (if z then pauliZ else 1)) v u := by
  have h := sqrt2_inv_sq
  cases x <;> cases z <;> cases u <;> cases v <;>
    simp [bell1, epr1, pauliX, pauliZ, Matrix.mul_apply, Matrix.one_apply, Complex.conj_ofReal] <;> linear_combination h

lemma frame_entry (x z v u : Bool) :
    ((if x then pauliX else 1) * (if z then pauliZ else 1)) v u =
      if u = (v ^^ x) then (if z && u then -1 else 1) else 0 := by
  cases x <;> cases z <;> cases u <;> cases v <;>
    simp [pauliX, pauliZ, Matrix.mul_apply, Matrix.one_apply]

lemma pauliFrame_apply (n : ℕ) (x z c a : Qubits n) :
    pauliFrame n x z c a =
      if a = (fun i => c i ^^ x i) then ∏ i, (if z i && a i then (-1 : ℂ) else 1) else 0 := by
  simp only [pauliFrame, Matrix.of_apply, frame_entry]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ (c i ^^ x i) := by
      by_contra hne; push Not at hne; exact h (funext hne)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma act_apply (n : ℕ) (x z : Qubits n) (ψ : EuclideanSpace ℂ (Qubits n)) (c : Qubits n) :
    act (pauliFrame n x z) ψ c =
      (∏ i, (if z i && (c i ^^ x i) then (-1 : ℂ) else 1)) * ψ (fun i => c i ^^ x i) := by
  simp only [act, PiLp.toLp_apply, Matrix.mulVec, dotProduct, pauliFrame_apply, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ]
  simp


theorem teleport_n_qubits (n : ℕ) (ψ : EuclideanSpace ℂ (Qubits n)) (x z : Qubits n) :
    teleportOutput (bellVec n x z) ψ (eprState n) = ((2 : ℂ) ^ n)⁻¹ • act (pauliFrame n x z) ψ ∧
      ‖teleportOutput (bellVec n x z) ψ (eprState n)‖ ^ 2 = ‖ψ‖ ^ 2 / 4 ^ n := by
  have key : teleportOutput (bellVec n x z) ψ (eprState n) =
      ((2 : ℂ) ^ n)⁻¹ • act (pauliFrame n x z) ψ := by
    ext c
    simp only [teleportOutput, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, act,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single c]
    · simp only [bellVec, eprState, PiLp.toLp_apply, pauliFrame, Matrix.of_apply, star_prod]
      have : ∀ i, star (bell1 (x i) (z i) (a i, c i)) * epr1 (c i, c i) =
          (1 / 2 : ℂ) * ((if x i then pauliX else 1) * (if z i then pauliZ else 1)) (c i) (a i) :=
        fun i => one_entry _ _ _ _
      calc (∏ i, star (bell1 (x i) (z i) (a i, c i))) * ψ a * ∏ i, epr1 (c i, c i)
          = (∏ i, (star (bell1 (x i) (z i) (a i, c i)) * epr1 (c i, c i))) * ψ a := by
            rw [Finset.prod_mul_distrib]; ring
        _ = _ := by
            simp_rw [this, Finset.prod_mul_distrib]
            simp [Finset.prod_const, Finset.card_univ]; ring
    · intro b _ hb
      obtain ⟨i, hi⟩ : ∃ i, b i ≠ c i := by
        by_contra hne; push Not at hne; exact hb (funext hne)
      have : eprState n (b, c) = 0 := by
        simp only [eprState, PiLp.toLp_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [epr1, hi])
      rw [this, mul_zero]
    · simp
  refine ⟨key, ?_⟩
  rw [key, norm_smul, mul_pow]
  have hn : ‖act (pauliFrame n x z) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp_rw [act_apply, norm_mul]
    have hs : ∀ c : Qubits n,
        ‖∏ i, (if z i && (c i ^^ x i) then (-1 : ℂ) else 1)‖ = 1 := by
      intro c; rw [norm_prod]; exact Finset.prod_eq_one fun i _ => by split_ifs <;> simp
    simp_rw [hs, one_mul]
    let e : Qubits n ≃ Qubits n :=
      { toFun := fun c i => c i ^^ x i, invFun := fun c i => c i ^^ x i,
        left_inv := fun c => by funext i; simp, right_inv := fun c => by funext i; simp }
    exact Fintype.sum_equiv e _ _ fun c => rfl
  rw [hn, norm_inv, norm_pow]
  simp [div_eq_inv_mul]
  left; rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem teleportOutput_gateResource {ι : Type*} [Fintype ι] (β : EuclideanSpace ℂ (ι × ι))
    (ψ : EuclideanSpace ℂ ι) (Φ : EuclideanSpace ℂ (ι × ι)) (U : Matrix ι ι ℂ) :
    teleportOutput β ψ (gateResource U Φ) = act U (teleportOutput β ψ Φ) := by
  ext c
  simp only [teleportOutput, gateResource, act, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun c' _ => ?_
  ring

lemma act_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    act (A * B) ψ = act A (act B ψ) := by
  simp [act, Matrix.mulVec_mulVec]

lemma act_one {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : EuclideanSpace ℂ ι) :
    act 1 ψ = ψ := by
  simp [act]

lemma act_smul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (r : ℂ) (ψ : EuclideanSpace ℂ ι) :
    act A (r • ψ) = r • act A ψ := by
  simp [act, Matrix.mulVec_smul]

lemma norm_act_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : star U * U = 1) (v : EuclideanSpace ℂ ι) : ‖act U v‖ = ‖v‖ := by
  have h : ‖act U v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    congr 1
    simp only [act, Matrix.star_mulVec]
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.star_eq_conjTranspose, hU, Matrix.one_mulVec, dotProduct_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end TeleportCliffordAux

open TeleportCliffordAux in
theorem solution (n : ℕ) (U : Matrix.unitaryGroup (Qubits n) ℂ)
    (ψ : EuclideanSpace ℂ (Qubits n)) (x z : Qubits n) :
    teleportOutput (bellVec n x z) ψ (gateResource (U : Matrix (Qubits n) (Qubits n) ℂ) (eprState n)) =
        ((2 : ℂ) ^ n)⁻¹ • act ((U : Matrix (Qubits n) (Qubits n) ℂ) * pauliFrame n x z) ψ ∧
      ‖teleportOutput (bellVec n x z) ψ
          (gateResource (U : Matrix (Qubits n) (Qubits n) ℂ) (eprState n))‖ ^ 2 =
        ‖ψ‖ ^ 2 / 4 ^ n ∧
      act ((U : Matrix (Qubits n) (Qubits n) ℂ) * pauliFrame n x z) ψ =
        act (((U : Matrix (Qubits n) (Qubits n) ℂ) * pauliFrame n x z *
          star (U : Matrix (Qubits n) (Qubits n) ℂ)) * (U : Matrix (Qubits n) (Qubits n) ℂ)) ψ ∧
      act (star ((U : Matrix (Qubits n) (Qubits n) ℂ) * pauliFrame n x z *
          star (U : Matrix (Qubits n) (Qubits n) ℂ)))
          (teleportOutput (bellVec n x z) ψ
            (gateResource (U : Matrix (Qubits n) (Qubits n) ℂ) (eprState n))) =
        ((2 : ℂ) ^ n)⁻¹ • act (U : Matrix (Qubits n) (Qubits n) ℂ) ψ ∧
      ∃ hR : pauliFrame n x z ∈ Matrix.unitaryGroup (Qubits n) ℂ,
        (⟨pauliFrame n x z, hR⟩ : Matrix.unitaryGroup (Qubits n) ℂ) ∈ pauliGroup n ∧
        ∀ k : ℕ, U ∈ cliffordLevel n (k + 1) →
          U * ⟨pauliFrame n x z, hR⟩ * U⁻¹ ∈ cliffordLevel n k := by
  obtain ⟨h1, h2⟩ := teleport_n_qubits n ψ x z
  have hUU : star (U : Matrix (Qubits n) (Qubits n) ℂ) * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have hO : teleportOutput (bellVec n x z) ψ
      (gateResource (U : Matrix (Qubits n) (Qubits n) ℂ) (eprState n)) =
      ((2 : ℂ) ^ n)⁻¹ • act ((U : Matrix (Qubits n) (Qubits n) ℂ) * pauliFrame n x z) ψ := by
    rw [teleportOutput_gateResource, h1, act_smul, act_mul]
  have hR : pauliFrame n x z ∈ Matrix.unitaryGroup (Qubits n) ℂ :=
    (TeleportGates.Ck.pauliFrame_mem_pauliGroup n x z).1
  have hRR : star (pauliFrame n x z) * pauliFrame n x z = 1 := Matrix.mem_unitaryGroup_iff'.mp hR
  refine ⟨hO, ?_, ?_, ?_, ?_⟩
  · rw [teleportOutput_gateResource, norm_act_unitary _ hUU, h2]
  · rw [Matrix.mul_assoc _ (star _), hUU, Matrix.mul_one]
  · rw [hO, act_smul, ← act_mul]
    congr 2
    simp only [star_mul, star_star, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (U : Matrix (Qubits n) (Qubits n) ℂ)), hUU, Matrix.one_mul, hRR,
      Matrix.mul_one]
  · obtain ⟨hR', hP⟩ := TeleportGates.Ck.pauliFrame_mem_pauliGroup n x z
    refine ⟨hR, hP, fun k hU => hU _ hP⟩
