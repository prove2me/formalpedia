-- Prove2me | solution 2 for ConstOverheadCompile.Main.Supplement.theorem_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-08T04:13:21.533002+00:00
-- url     : https://prove2.me/submissions/3a8bf79f-ecda-4730-90a8-22f5890c5ba4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_a2.hex_9e.Def_ConstOverheadCompile_Main_GateSets
import Definitions.hex_47.hex_d7.Def_ConstOverheadCompile_Main_Supplement_PhaseGradient
import Definitions.hex_c1.hex_43.Def_ConstOverheadCompile_Main_Supplement_LCU
import Definitions.hex_95.hex_1c.Def_CliffordTApprox_Ancilla_Setting
import Theorems.hex_c6.hex_d6.Thm_ConstOverheadCompile_Main_Supplement_theorem_10
import Theorems.hex_8a.hex_ae.Thm_CliffordTApprox_Ancilla_main_result

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open QAlgorithms.Papers.Independent.Renew46.P12 (initializedMap idealMap)

namespace Theorem3Proof

/-! ### Part 1: `gradExp` vs `gradState` and basic norms -/

lemma sum_half_pow (n : ℕ) :
    ∑ j : Fin n, ((1 : ℝ) / 2) ^ ((j : ℕ) + 1) = 1 - ((1 : ℝ) / 2) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

lemma gradExp_eq_phase_gradState (n : ℕ) :
    gradExp n =
      Complex.exp (-((Real.pi * (1 - ((1 : ℝ) / 2) ^ n) : ℝ) : ℂ) * Complex.I) • gradState n := by
  ext x
  simp only [gradExp, gradState, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hres : ∀ j : Fin n,
      resourceVec (Real.pi / 2 ^ (j : ℕ)) (x j) =
        (if x j then Complex.exp (((Real.pi / 2 ^ (j : ℕ) : ℝ) : ℂ) * Complex.I) else 1) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    intro j
    unfold resourceVec rot plusVec
    simp [Matrix.mulVec_diagonal]
  simp_rw [hres, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_assoc, Complex.ofReal_pow]
  congr 1
  have hprod : (∏ j : Fin n,
      if x j then Complex.exp (((Real.pi / 2 ^ (j : ℕ) : ℝ) : ℂ) * Complex.I) else 1) =
      Complex.exp (∑ j : Fin n,
        if x j then (((Real.pi / 2 ^ (j : ℕ) : ℝ) : ℂ) * Complex.I) else 0) := by
    rw [Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro j _
    split_ifs <;> simp
  rw [hprod, ← Complex.exp_add]
  congr 1
  unfold gradHamEig
  rw [← sum_half_pow n]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases x j
  · simp
  · simp; ring

lemma norm_gradExp (n : ℕ) : ‖gradExp n‖ = 1 := by
  have hsq : ‖gradExp n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ x : Qubits n, ‖gradExp n x‖ ^ 2 = ((1 / 2 : ℝ) ^ n) := by
      intro x
      unfold gradExp
      have hexp : ‖Complex.exp (-((gradHamEig n x : ℝ) : ℂ) * Complex.I)‖ = 1 := by
        rw [show -((gradHamEig n x : ℝ) : ℂ) * Complex.I = (((-gradHamEig n x : ℝ) : ℂ) * Complex.I) by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      simp only [norm_mul, hexp, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ ^ n)]
      rw [← pow_mul, mul_comm n 2, pow_mul]
      norm_num [inv_pow]
    simp_rw [hcoord]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [← mul_pow]; norm_num
  nlinarith [norm_nonneg (gradExp n)]

lemma norm_padZero {n : ℕ} (a : ℕ) (ψ : EuclideanSpace ℂ (Qubits n)) :
    ‖padZero a ψ‖ = ‖ψ‖ := by
  have hsq : ‖padZero a ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let e : Qubits (n + a) ≃ Qubits n × Qubits a :=
      { toFun := fun z => (fun i => z (Fin.castAdd a i), fun i => z (Fin.natAdd n i))
        invFun := fun p => Fin.append p.1 p.2
        left_inv := fun z => by
          funext i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simp [Fin.append_left]
          · simp [Fin.append_right]
        right_inv := fun ⟨x, y⟩ => by
          ext i <;> simp [Fin.append_left, Fin.append_right] }
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    have hinner : ∀ y : Qubits a,
        ‖padZero a ψ (Fin.append x y)‖ ^ 2 =
          if y = (fun _ => false) then ‖ψ x‖ ^ 2 else 0 := by
      intro y
      unfold padZero
      simp only [Fin.append_left, Fin.append_right]
      by_cases hy : y = (fun _ => false)
      · subst hy; simp
      · have hnot : ¬ ∀ i : Fin a, y i = false := by
          intro h; apply hy; funext i; exact h i
        simp [hy, hnot]
    dsimp only [e, Equiv.coe_fn_symm_mk]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq' Finset.univ (fun _ : Fin a => false)]
    simp
  nlinarith [norm_nonneg (padZero a ψ), norm_nonneg ψ]

/-! ### Part 2: Circuit combinators over `CliffordT` -/

lemma circuit_unitary_append {S : Set Gate} {n : ℕ} (c₁ c₂ : Circuit S n) :
    (c₁ ++ c₂).unitary = c₂.unitary * c₁.unitary := by
  simp [Circuit.unitary]

lemma circuit_size_append {S : Set Gate} {n : ℕ} (c₁ c₂ : Circuit S n) :
    (c₁ ++ c₂).size = c₁.size + c₂.size := List.length_append

lemma act_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act (A * B) v = act A (act B v) := by
  ext i
  simp [act, Matrix.mulVec_mulVec]

lemma act_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℂ ι) :
    act (1 : Matrix ι ι ℂ) v = v := by
  ext i
  simp [act]

lemma act_add {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act (A + B) v = act A v + act B v := by
  ext i
  simp [act, Matrix.add_mulVec]

lemma act_sub {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act (A - B) v = act A v - act B v := by
  ext i
  simp [act, Matrix.sub_mulVec]

lemma act_smul {ι : Type*} [Fintype ι] (c : ℂ) (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act (c • A) v = c • act A v := by
  ext i
  simp [act, Matrix.smul_mulVec]

lemma act_vadd {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    act A (u + v) = act A u + act A v := by
  ext i
  simp [act, Matrix.mulVec_add]

lemma act_vsub {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    act A (u - v) = act A u - act A v := by
  ext i
  simp [act, Matrix.mulVec_sub]

lemma act_vsmul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℂ) (v : EuclideanSpace ℂ ι) :
    act A (c • v) = c • act A v := by
  ext i
  simp [act, Matrix.mulVec_smul]

lemma inner_act_left {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    @inner ℂ _ _ (act A u) v = @inner ℂ _ _ u (act (star A) v) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, act, WithLp.ofLp_toLp,
    Matrix.star_eq_conjTranspose]
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma act_vecMulVec_general {ι : Type*} [Fintype ι] (u w v : EuclideanSpace ℂ ι) :
    act (Matrix.vecMulVec u (star w)) v = @inner ℂ _ _ w v • u := by
  ext i
  simp only [act, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
    WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma act_vecMulVec {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℂ ι) :
    act (Matrix.vecMulVec u (star v)) v = @inner ℂ _ _ v v • u :=
  act_vecMulVec_general u v v

lemma ampAmp_iterate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U P : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (hP_idem : P * P = P) (hP_herm : star P = P)
    (hψ₀ : ‖ψ₀‖ = 1) :
    let ψ := act U ψ₀
    let g := act P ψ
    let p := ‖g‖
    0 < p → p < 1 →
      let θ := Real.arcsin p
      let g_hat := ((p⁻¹ : ℝ) : ℂ) • g
      let R_good : Matrix ι ι ℂ := 1 - (2 : ℂ) • P
      let R_0 : Matrix ι ι ℂ := 1 - (2 : ℂ) • (Matrix.vecMulVec ψ₀ (star ψ₀))
      let Q : Matrix ι ι ℂ := U * R_0 * star U * R_good
      ∀ r : ℕ, ‖act (Q ^ r) ψ - ((-1 : ℂ) ^ r) • g_hat‖ ≤ |Real.pi / 2 - (2 * (r : ℝ) + 1) * θ| := by
  intro ψ g p hp0 hp1 θ g_hat R_good R_0 Q r
  have hψ_norm : ‖ψ‖ = 1 := by
    rw [act_norm_of_mem_unitaryGroup hU, hψ₀]
  let b := ψ - g
  have hgb_inner : @inner ℂ _ _ g b = 0 := by
    show @inner ℂ _ _ (act P ψ) (ψ - act P ψ) = 0
    rw [inner_sub_right, inner_act_left P ψ (act P ψ), hP_herm, ← act_mul P P ψ, hP_idem,
      inner_act_left P ψ ψ, hP_herm, sub_self]
  have hpyth : ‖g‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have h1 : ‖g + b‖ ^ 2 = ‖g‖ ^ 2 + ‖b‖ ^ 2 := by
      rw [@norm_add_sq ℂ]
      simp [hgb_inner]
    have hgb : g + b = ψ := add_sub_cancel g ψ
    rw [hgb, hψ_norm, one_pow] at h1
    exact h1.symm
  have hb_norm : ‖b‖ = Real.sqrt (1 - p ^ 2) := by
    have hsq : ‖b‖ ^ 2 = 1 - p ^ 2 := by linarith
    rw [← hsq, Real.sqrt_sq (norm_nonneg b)]
  have hb_pos : 0 < ‖b‖ := by
    rw [hb_norm]
    exact Real.sqrt_pos.mpr (by nlinarith)
  let b_hat := (((‖b‖⁻¹ : ℝ) : ℂ)) • b
  have hg_hat_norm : ‖g_hat‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (ne_of_gt hp0)
  have hb_hat_norm : ‖b_hat‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (ne_of_gt hb_pos)
  have hghbh_inner : @inner ℂ _ _ g_hat b_hat = 0 := by
    simp [g_hat, b_hat, inner_smul_left, inner_smul_right, hgb_inner]
  have hbhgh_inner : @inner ℂ _ _ b_hat g_hat = 0 := by
    rw [← inner_conj_symm, hghbh_inner, map_zero]
  have hsin : Real.sin θ = p := Real.sin_arcsin (by linarith) (by linarith)
  have hcos : Real.cos θ = ‖b‖ := by
    rw [hb_norm, Real.cos_arcsin]
  let v : ℝ → EuclideanSpace ℂ ι := fun α =>
    ((Real.sin α : ℝ) : ℂ) • g_hat + ((Real.cos α : ℝ) : ℂ) • b_hat
  have hψ_eq : ψ = v θ := by
    dsimp only [v, g_hat, b_hat]
    rw [hsin, hcos, smul_smul, smul_smul]
    norm_cast
    rw [mul_inv_cancel₀ (ne_of_gt hp0), mul_inv_cancel₀ (ne_of_gt hb_pos)]
    simp [b]
  have hPg : act P g = g := by
    show act P (act P ψ) = act P ψ
    rw [← act_mul, hP_idem]
  have hPb : act P b = 0 := by
    show act P (ψ - act P ψ) = 0
    rw [act_vsub, ← act_mul P P ψ, hP_idem, sub_self]
  have hRgood_g : act R_good g_hat = -g_hat := by
    dsimp only [R_good, g_hat]
    rw [act_sub, act_one, act_smul, act_vsmul, hPg]
    module
  have hRgood_b : act R_good b_hat = b_hat := by
    dsimp only [R_good, b_hat]
    rw [act_sub, act_one, act_smul, act_vsmul, hPb, smul_zero, smul_zero, sub_zero]
  have hR0_act : ∀ w : EuclideanSpace ℂ ι,
      act (U * R_0 * star U) w = w - (2 : ℂ) • (@inner ℂ _ _ ψ w • ψ) := by
    intro w
    dsimp only [R_0]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      (Matrix.mem_unitaryGroup_iff.mp hU), act_sub, act_one]
    congr 1
    rw [Matrix.mul_smul, Matrix.smul_mul, act_smul]
    congr 1
    rw [act_mul, act_mul, act_vecMulVec_general, act_vsmul]
    congr 1
    rw [← inner_act_left]
  have hQ_step : ∀ α : ℝ, act Q (v α) = -(v (α + 2 * θ)) := by
    intro α
    dsimp only [Q]
    rw [act_mul]
    have hRg : act R_good (v α) =
        -((Real.sin α : ℝ) : ℂ) • g_hat + ((Real.cos α : ℝ) : ℂ) • b_hat := by
      dsimp only [v]
      rw [act_vadd, act_vsmul R_good ((Real.sin α : ℝ) : ℂ) g_hat,
        act_vsmul R_good ((Real.cos α : ℝ) : ℂ) b_hat, hRgood_g, hRgood_b]
      simp [smul_neg]
    rw [hRg, hR0_act]
    have hinner : @inner ℂ _ _ ψ (-((Real.sin α : ℝ) : ℂ) • g_hat + ((Real.cos α : ℝ) : ℂ) • b_hat) =
        ((Real.cos (α + θ) : ℝ) : ℂ) := by
      rw [hψ_eq]
      dsimp only [v]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        inner_neg_right, hghbh_inner, hbhgh_inner, inner_self_eq_norm_sq_to_K,
        hg_hat_norm, hb_hat_norm]
      simp only [Complex.conj_ofReal, one_pow, Complex.ofReal_one, mul_one, mul_zero,
        add_zero, zero_add, neg_mul, Real.cos_add]
      push_cast
      ring
    rw [hinner, hψ_eq]
    dsimp only [v]
    have h1 : -Real.sin α - 2 * Real.cos (α + θ) * Real.sin θ = -Real.sin (α + 2 * θ) := by
      rw [show α + 2 * θ = (α + θ) + θ by ring, Real.sin_add (α + θ) θ, Real.sin_add, Real.cos_add]
      linear_combination Real.sin α * Real.sin_sq_add_cos_sq θ
    have h2 : Real.cos α - 2 * Real.cos (α + θ) * Real.cos θ = -Real.cos (α + 2 * θ) := by
      rw [show α + 2 * θ = (α + θ) + θ by ring, Real.cos_add (α + θ) θ, Real.sin_add, Real.cos_add]
      linear_combination -Real.cos α * Real.sin_sq_add_cos_sq θ
    have h1C : -((Real.sin α : ℝ) : ℂ) - 2 * ((Real.cos (α + θ) : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ) =
        -((Real.sin (α + 2 * θ) : ℝ) : ℂ) := by exact_mod_cast h1
    have h2C : ((Real.cos α : ℝ) : ℂ) - 2 * ((Real.cos (α + θ) : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) =
        -((Real.cos (α + 2 * θ) : ℝ) : ℂ) := by exact_mod_cast h2
    ext i
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    linear_combination g_hat i * h1C + b_hat i * h2C
  have hQr : ∀ m : ℕ, act (Q ^ m) ψ = ((-1 : ℂ) ^ m) • v ((2 * (m : ℝ) + 1) * θ) := by
    intro m
    induction m with
    | zero =>
      simp [act_one, hψ_eq]
    | succ k ih =>
      rw [pow_succ', act_mul, ih, act_vsmul, hQ_step]
      have harg : (2 * (k : ℝ) + 1) * θ + 2 * θ = (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ := by
        push_cast; ring
      rw [harg, pow_succ', smul_neg, neg_one_mul, neg_smul]
  rw [hQr r, ← smul_sub, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  let β := (2 * (r : ℝ) + 1) * θ
  have hdiff_sq : ‖v β - g_hat‖ ^ 2 = (Real.sin β - 1) ^ 2 + (Real.cos β) ^ 2 := by
    have hvsub : v β - g_hat = (((Real.sin β - 1 : ℝ) : ℂ)) • g_hat + ((Real.cos β : ℝ) : ℂ) • b_hat := by
      dsimp [v]; ext i; simp; ring
    rw [hvsub, @norm_add_sq ℂ]
    have hre : RCLike.re (@inner ℂ _ _ ((((Real.sin β - 1 : ℝ) : ℂ)) • g_hat) (((Real.cos β : ℝ) : ℂ) • b_hat)) = 0 := by
      simp [hghbh_inner]
    rw [hre]
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, hg_hat_norm, hb_hat_norm,
      mul_one, sq_abs, mul_zero, add_zero]
  have hle_sq : ‖v β - g_hat‖ ^ 2 ≤ |Real.pi / 2 - β| ^ 2 := by
    rw [hdiff_sq, sq_abs]
    have hcos_eq : (Real.sin β - 1) ^ 2 + (Real.cos β) ^ 2 = 2 - 2 * Real.cos (Real.pi / 2 - β) := by
      rw [Real.cos_pi_div_two_sub]
      have := Real.sin_sq_add_cos_sq β
      nlinarith
    rw [hcos_eq]
    have hcos_lb : 1 - (Real.pi / 2 - β) ^ 2 / 2 ≤ Real.cos (Real.pi / 2 - β) :=
      Real.one_sub_sq_div_two_le_cos
    linarith
  nlinarith [norm_nonneg (v β - g_hat), abs_nonneg (Real.pi / 2 - β)]

/-! ### Part 4: `embedOp`, `embedCircuit`, `adjointCircuit` -/

lemma embedOp_star {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    star (embedOp M w) = embedOp (star M) w := by
  ext y z
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, embedOp, Matrix.of_apply]
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · have h' : ∀ a : Fin n, a ∉ Set.range w → z a = y a := fun a ha => (h a ha).symm
    rw [if_pos h', if_pos h]
  · have h' : ¬ ∀ a : Fin n, a ∉ Set.range w → z a = y a := fun h' => h (fun a ha => (h' a ha).symm)
    rw [if_neg h', if_neg h, star_zero]

lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    let f : Qubits k → Qubits n := fun u a =>
      if h : a ∈ Set.range w then u (Classical.choose h) else y a
    have hf_comp : ∀ u : Qubits k, f u ∘ w = u := by
      intro u; funext i
      have hmem : w i ∈ Set.range w := ⟨i, rfl⟩
      dsimp [f]; rw [dif_pos hmem]
      exact congrArg u (w.injective (Classical.choose_spec hmem))
    have hf_off : ∀ u : Qubits k, ∀ a : Fin n, a ∉ Set.range w → f u a = y a := by
      intro u a ha; dsimp [f]; rw [dif_neg ha]
    have hf_inj : Function.Injective f := by
      intro u₁ u₂ h
      rw [← hf_comp u₁, ← hf_comp u₂, h]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun _ _ _ _ h => hf_inj h)]
      apply Finset.sum_congr rfl
      intro u _
      have h1 : ∀ a : Fin n, a ∉ Set.range w → y a = f u a := fun a ha => (hf_off u a ha).symm
      have h2 : ∀ a : Fin n, a ∉ Set.range w → f u a = z a := fun a ha => (hf_off u a ha).trans (hyz a ha)
      rw [if_pos h1, if_pos h2, hf_comp u]
    · intro x _ hx
      by_cases h1 : ∀ a : Fin n, a ∉ Set.range w → y a = x a
      · exfalso; apply hx
        refine Finset.mem_image.mpr ⟨x ∘ w, Finset.mem_univ _, ?_⟩
        funext a
        by_cases ha : a ∈ Set.range w
        · rcases ha with ⟨i, rfl⟩
          exact congrFun (hf_comp (x ∘ w)) i
        · exact (hf_off (x ∘ w) a ha).trans (h1 a ha)
      · rw [if_neg h1, zero_mul]
  · rw [if_neg hyz]
    symm
    apply Finset.sum_eq_zero
    intro x _
    by_cases h1 : ∀ a : Fin n, a ∉ Set.range w → y a = x a
    · have h2 : ¬ ∀ a : Fin n, a ∉ Set.range w → x a = z a := by
        intro h2; exact hyz (fun a ha => (h1 a ha).trans (h2 a ha))
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma embedOp_comp {k m n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w₁ : Fin k ↪ Fin m) (w₂ : Fin m ↪ Fin n) :
    embedOp (embedOp M w₁) w₂ = embedOp M (w₁.trans w₂) := by
  ext y z
  simp only [embedOp, Matrix.of_apply]
  by_cases h2 : ∀ a : Fin n, a ∉ Set.range w₂ → y a = z a
  · rw [if_pos h2]
    by_cases h1 : ∀ b : Fin m, b ∉ Set.range w₁ → (y ∘ w₂) b = (z ∘ w₂) b
    · rw [if_pos h1]
      have h12 : ∀ a : Fin n, a ∉ Set.range (w₁.trans w₂) → y a = z a := by
        intro a ha
        by_cases ha2 : a ∈ Set.range w₂
        · rcases ha2 with ⟨b, rfl⟩
          apply h1 b
          intro hb1
          rcases hb1 with ⟨c, rfl⟩
          exact ha ⟨c, rfl⟩
        · exact h2 a ha2
      rw [if_pos h12]
      rfl
    · rw [if_neg h1]
      have hnot : ¬ ∀ a : Fin n, a ∉ Set.range (w₁.trans w₂) → y a = z a := by
        intro h12; apply h1; intro b hb
        apply h12 (w₂ b)
        rintro ⟨c, hc⟩
        exact hb ⟨c, w₂.injective hc⟩
      rw [if_neg hnot]
  · rw [if_neg h2]
    have hnot : ¬ ∀ a : Fin n, a ∉ Set.range (w₁.trans w₂) → y a = z a := by
      intro h12; apply h2; intro a ha
      apply h12 a
      rintro ⟨c, rfl⟩
      exact ha ⟨w₁ c, rfl⟩
    rw [if_neg hnot]

def embedCircuit {S : Set Gate} {k n : ℕ} (c : Circuit S k) (w : Fin k ↪ Fin n) : Circuit S n :=
  c.map fun g => ⟨g.gate, g.mem, g.wires.trans w⟩

lemma embedCircuit_size {S : Set Gate} {k n : ℕ} (c : Circuit S k) (w : Fin k ↪ Fin n) :
    (embedCircuit c w).size = c.size := List.length_map _

lemma embedCircuit_unitary {S : Set Gate} {k n : ℕ} (c : Circuit S k) (w : Fin k ↪ Fin n) :
    (embedCircuit c w).unitary = embedOp c.unitary w := by
  induction c with
  | nil => simp [embedCircuit, Circuit.unitary, embedOp_one]
  | cons g gs ih =>
    simp only [embedCircuit, List.map_cons, Circuit.unitary, List.reverse_cons, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    rw [embedOp_mul, embedOp_comp, ih]

lemma star_hadamard : star hadamard = hadamard := by
  ext a b
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, hadamard, Matrix.of_apply]
  cases a <;> cases b <;> simp

lemma star_cnot : star cnot = cnot := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, cnot, Matrix.of_apply]
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp

lemma gateT_pow_seven : gateT ^ 7 = star gateT := by
  have hpow : ∀ k : ℕ, gateT ^ k = Matrix.diagonal (fun a : Bool =>
      if a then (Complex.exp (Complex.I * Real.pi / 4)) ^ k else 1) := by
    intro k
    induction k with
    | zero =>
      ext a b; cases a <;> cases b <;> simp [Matrix.one_apply, Matrix.diagonal]
    | succ m ih =>
      rw [pow_succ, ih]
      ext a b
      simp only [gateT, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      split_ifs with hab ha
      · subst hab; rw [pow_succ]
      · simp
      · rfl
  rw [hpow 7]
  ext a b
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, gateT, Matrix.diagonal_apply]
  cases a <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, star_zero, star_one]
  rw [Complex.star_def, ← Complex.exp_nat_mul, ← Complex.exp_conj]
  rw [show (starRingEnd ℂ) (Complex.I * ↑Real.pi / 4) = -(Complex.I * ↑Real.pi / 4) by
    simp [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨1, ?_⟩
  push_cast
  ring

lemma gateT_mul_star : gateT * star gateT = 1 := by
  ext a b
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, gateT,
    Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
  cases a <;> cases b <;> simp [Fintype.sum_bool]
  rw [← Complex.exp_conj, ← Complex.exp_add]
  rw [show Complex.I * ↑Real.pi / 4 + (starRingEnd ℂ) (Complex.I * ↑Real.pi / 4) = 0 by
    simp [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring]
  exact Complex.exp_zero

lemma cnot_mul_self : cnot * cnot = 1 := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp only [cnot, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Fintype.sum_bool]
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp

lemma CliffordT_gate_unitary {g : Gate} (hg : g ∈ CliffordT) :
    g.mat ∈ Matrix.unitaryGroup (Qubits g.arity) ℂ := by
  rcases hg with rfl | rfl | rfl
  · rw [Matrix.mem_unitaryGroup_iff]
    change (hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) *
      star (hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) = 1
    ext y z
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have hmul : (hadamard * star hadamard) (y 0) (z 0) = (1 : Matrix Bool Bool ℂ) (y 0) (z 0) := by
      rw [star_hadamard, hadamard_mul_self]
    rw [Matrix.mul_apply] at hmul
    have hsum : ∑ x : Qubits 1, hadamard (y 0) (x 0) * star (hadamard (z 0) (x 0)) =
        ∑ b : Bool, hadamard (y 0) b * star (hadamard (z 0) b) := by
      let e : Qubits 1 ≃ Bool :=
        { toFun := fun x => x 0, invFun := fun b _ => b,
          left_inv := fun x => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
      exact Equiv.sum_comp e (fun b => hadamard (y 0) b * star (hadamard (z 0) b))
    rw [hsum]
    simpa [Matrix.one_apply, funext_iff, Fin.forall_fin_one] using hmul
  · rw [Matrix.mem_unitaryGroup_iff]
    change (gateT.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) *
      star (gateT.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) = 1
    ext y z
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have hmul : (gateT * star gateT) (y 0) (z 0) = (1 : Matrix Bool Bool ℂ) (y 0) (z 0) := by
      rw [gateT_mul_star]
    rw [Matrix.mul_apply] at hmul
    have hsum : ∑ x : Qubits 1, gateT (y 0) (x 0) * star (gateT (z 0) (x 0)) =
        ∑ b : Bool, gateT (y 0) b * star (gateT (z 0) b) := by
      let e : Qubits 1 ≃ Bool :=
        { toFun := fun x => x 0, invFun := fun b _ => b,
          left_inv := fun x => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
      exact Equiv.sum_comp e (fun b => gateT (y 0) b * star (gateT (z 0) b))
    rw [hsum]
    simpa [Matrix.one_apply, funext_iff, Fin.forall_fin_one] using hmul
  · rw [Matrix.mem_unitaryGroup_iff]
    change (cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1))) *
      star (cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1))) = 1
    ext y z
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have hmul : (cnot * star cnot) (y 0, y 1) (z 0, z 1) = (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) (y 0, y 1) (z 0, z 1) := by
      rw [star_cnot, cnot_mul_self]
    rw [Matrix.mul_apply] at hmul
    have hsum : ∑ x : Qubits 2, cnot (y 0, y 1) (x 0, x 1) * star (cnot (z 0, z 1) (x 0, x 1)) =
        ∑ b : Bool × Bool, cnot (y 0, y 1) b * star (cnot (z 0, z 1) b) := by
      let e : Qubits 2 ≃ Bool × Bool :=
        { toFun := fun x => (x 0, x 1),
          invFun := fun p i => if i = 0 then p.1 else p.2,
          left_inv := fun x => by funext i; fin_cases i <;> rfl,
          right_inv := fun ⟨_, _⟩ => rfl }
      exact Equiv.sum_comp e (fun b => cnot (y 0, y 1) b * star (cnot (z 0, z 1) b))
    rw [hsum]
    simpa [Matrix.one_apply, funext_iff, Fin.forall_fin_two] using hmul

lemma embedOp_mem_unitaryGroup {k n : ℕ} {M : Matrix (Qubits k) (Qubits k) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp M w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, embedOp_star, ← embedOp_mul,
    Matrix.mem_unitaryGroup_iff.mp hM, embedOp_one]

lemma circuit_unitary_mem_unitaryGroup {n : ℕ} (c : Circuit CliffordT n) :
    c.unitary ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  induction c with
  | nil => simp [Circuit.unitary]
  | cons g gs ih =>
    simp only [Circuit.unitary, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    exact Submonoid.mul_mem _ ih (embedOp_mem_unitaryGroup (CliffordT_gate_unitary g.mem) g.wires)

open Classical in
noncomputable def adjointGate {n : ℕ} (g : GateApp CliffordT n) : Circuit CliffordT n :=
  if g.gate = Gate.ofMatrix1 gateT then List.replicate 7 g else [g]

lemma adjointGate_size {n : ℕ} (g : GateApp CliffordT n) :
    (adjointGate g).size ≤ 7 := by
  unfold adjointGate
  split_ifs <;> simp [Circuit.size]

lemma adjointGate_unitary {n : ℕ} (g : GateApp CliffordT n) :
    (adjointGate g).unitary = star (embedOp g.gate.mat g.wires) := by
  unfold adjointGate
  rw [embedOp_star]
  split_ifs with hT
  · simp only [Circuit.unitary, List.map_replicate, List.reverse_replicate, List.prod_replicate]
    have hpow : ∀ m : ℕ, (embedOp g.gate.mat g.wires) ^ m = embedOp (g.gate.mat ^ m) g.wires := by
      intro m
      induction m with
      | zero => simp [embedOp_one]
      | succ k ih => rw [pow_succ, pow_succ, ih, ← embedOp_mul]
    rw [hpow 7]
    congr 1
    rcases g with ⟨gate, mem, wires⟩
    dsimp at hT ⊢
    subst hT
    have hsub : ∀ m : ℕ, (gateT.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) ^ m =
        (gateT ^ m).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) := by
      intro m
      induction m with
      | zero =>
        ext y z
        simp only [pow_zero, Matrix.one_apply, Matrix.submatrix_apply, funext_iff, Fin.forall_fin_one]
      | succ k ih =>
        rw [pow_succ, pow_succ, ih]
        ext y z
        simp only [Matrix.mul_apply, Matrix.submatrix_apply]
        let e : Qubits 1 ≃ Bool :=
          { toFun := fun x => x 0, invFun := fun b _ => b,
            left_inv := fun x => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
        exact Equiv.sum_comp e (fun b => (gateT ^ k) (y 0) b * gateT b (z 0))
    exact (hsub 7).trans (by rw [gateT_pow_seven]; rfl)
  · simp only [Circuit.unitary, List.map_singleton, List.reverse_singleton, List.prod_singleton]
    congr 1
    rcases g with ⟨gate, mem, wires⟩
    dsimp at hT ⊢
    rcases mem with rfl | rfl | rfl
    · change hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) =
        star (hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0))
      ext y z
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
      exact (congrFun (congrFun star_hadamard (y 0)) (z 0)).symm
    · exact absurd rfl hT
    · change cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1)) =
        star (cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1)))
      ext y z
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
      exact (congrFun (congrFun star_cnot (y 0, y 1)) (z 0, z 1)).symm

noncomputable def adjointCircuit {n : ℕ} (c : Circuit CliffordT n) : Circuit CliffordT n :=
  (c.map adjointGate).reverse.flatten

lemma adjointCircuit_size {n : ℕ} (c : Circuit CliffordT n) :
    (adjointCircuit c).size ≤ 7 * c.size := by
  induction c with
  | nil => simp [adjointCircuit, Circuit.size]
  | cons g gs ih =>
    simp only [adjointCircuit, List.map_cons, List.reverse_cons, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, Circuit.size, List.length_append,
      List.length_cons] at ih ⊢
    have hg := adjointGate_size g
    simp only [Circuit.size] at hg
    omega

lemma adjointCircuit_unitary {n : ℕ} (c : Circuit CliffordT n) :
    (adjointCircuit c).unitary = star c.unitary := by
  induction c with
  | nil => simp [adjointCircuit, Circuit.unitary]
  | cons g gs ih =>
    simp only [adjointCircuit, List.map_cons, List.reverse_cons, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil] at ih ⊢
    rw [circuit_unitary_append, ih, adjointGate_unitary]
    simp only [Circuit.unitary, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, star_mul]

/-! ### Part 5: Elementary gates, CCZ, Toffoli, and multi-qubit reflection about `|0^m⟩` -/

def emb1 {n : ℕ} (w : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => w, fun i j _ => by fin_cases i; fin_cases j; rfl⟩

def emb2 {n : ℕ} (c t : Fin n) (hct : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨fun i => if i = 0 then c else t, fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all⟩

noncomputable def gateH {n : ℕ} (w : Fin n) : GateApp CliffordT n :=
  ⟨Gate.ofMatrix1 hadamard, by simp [CliffordT], emb1 w⟩

noncomputable def gateTApp {n : ℕ} (w : Fin n) : GateApp CliffordT n :=
  ⟨Gate.ofMatrix1 gateT, by simp [CliffordT], emb1 w⟩

def gateCNOT {n : ℕ} (c t : Fin n) (hct : c ≠ t) : GateApp CliffordT n :=
  ⟨Gate.ofMatrix2 cnot, by simp [CliffordT], emb2 c t hct⟩

lemma act_ket_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (z : ι) :
    act M (ket z) = WithLp.toLp 2 (fun y => M y z) := by
  ext y
  simp [act, ket, Matrix.mulVec, dotProduct]

lemma act_gateT_ket {n : ℕ} (w : Fin n) (z : Qubits n) :
    act (Circuit.unitary [gateTApp w]) (ket z) =
      (if z w then Complex.exp (Complex.I * Real.pi / 4) else 1) • ket z := by
  rw [act_ket_eq]
  ext y
  simp only [Circuit.unitary, List.map_singleton, List.reverse_singleton, List.prod_singleton,
    gateTApp, embedOp, Matrix.of_apply, Gate.ofMatrix1, Matrix.submatrix_apply, Function.comp_apply,
    gateT, Matrix.diagonal_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, ket, PiLp.single_apply]
  have hemb : emb1 w 0 = w := rfl
  by_cases hyz : y = z
  · subst hyz; simp [hemb]
  · rw [if_neg hyz, mul_zero]
    split_ifs with h1 h2
    · exfalso; apply hyz; funext a
      rw [hemb] at h2
      by_cases haw : a = w
      · subst haw; exact h2
      · exact h1 a (by rintro ⟨i, hi⟩; exact haw hi.symm)
    · exfalso; apply hyz; funext a
      rw [hemb] at h2
      by_cases haw : a = w
      · subst haw; exact h2
      · exact h1 a (by rintro ⟨i, hi⟩; exact haw hi.symm)
    · rfl
    · rfl

lemma act_gateT_pow_ket {n : ℕ} (w : Fin n) (m : ℕ) (z : Qubits n) :
    act (Circuit.unitary (List.replicate m (gateTApp w))) (ket z) =
      (if z w then (Complex.exp (Complex.I * Real.pi / 4)) ^ m else 1) • ket z := by
  induction m with
  | zero => simp [Circuit.unitary, act_one]
  | succ k ih =>
    rw [List.replicate_succ, show gateTApp w :: List.replicate k (gateTApp w) =
      [gateTApp w] ++ List.replicate k (gateTApp w) from rfl,
      circuit_unitary_append, act_mul, act_gateT_ket, act_vsmul, ih, smul_smul]
    cases z w <;> simp [pow_succ']

lemma act_gateZ_ket {n : ℕ} (w : Fin n) (z : Qubits n) :
    act (Circuit.unitary (List.replicate 4 (gateTApp w))) (ket z) =
      (if z w then (-1 : ℂ) else 1) • ket z := by
  rw [act_gateT_pow_ket]
  cases z w
  · simp
  · simp only [↓reduceIte, ← Complex.exp_nat_mul]
    push_cast
    rw [show (4 : ℂ) * (Complex.I * ↑Real.pi / 4) = ↑Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]

lemma act_cnot_ket {n : ℕ} (c t : Fin n) (hct : c ≠ t) (z : Qubits n) :
    act (Circuit.unitary [gateCNOT c t hct]) (ket z) =
      ket (Function.update z t (xor (z t) (z c))) := by
  rw [act_ket_eq]
  ext y
  simp only [Circuit.unitary, List.map_singleton, List.reverse_singleton, List.prod_singleton,
    gateCNOT, embedOp, Matrix.of_apply, Gate.ofMatrix2, Matrix.submatrix_apply, Function.comp_apply,
    cnot, ket, PiLp.single_apply]
  have hemb0 : emb2 c t hct 0 = c := rfl
  have hemb1 : emb2 c t hct 1 = t := rfl
  by_cases hy : y = Function.update z t (xor (z t) (z c))
  · subst hy
    rw [if_pos rfl]
    have h1 : ∀ a : Fin n, a ∉ Set.range (emb2 c t hct) →
        Function.update z t (xor (z t) (z c)) a = z a := by
      intro a ha
      have hat : a ≠ t := fun h => ha ⟨1, h.symm⟩
      simp [Function.update_of_ne hat]
    rw [if_pos h1, hemb0, hemb1]
    simp [Function.update_self, Function.update_of_ne hct]
  · rw [if_neg hy]
    split_ifs with h1 h2
    · exfalso; apply hy; funext a
      rw [hemb0, hemb1] at h2
      by_cases hat : a = t
      · subst hat; simp [Function.update_self, h2.2]
      · simp only [Function.update_of_ne hat]
        by_cases hac : a = c
        · subst hac; exact h2.1
        · apply h1 a
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hac hi.symm
          · exact hat hi.symm
    · rfl
    · rfl

lemma act_gateH_ket {n : ℕ} (w : Fin n) (z : Qubits n) :
    act (Circuit.unitary [gateH w]) (ket z) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (Function.update z w false) +
          (if z w then (-1 : ℂ) else 1) • ket (Function.update z w true)) := by
  rw [act_ket_eq]
  ext y
  simp only [Circuit.unitary, List.map_singleton, List.reverse_singleton, List.prod_singleton,
    gateH, embedOp, Matrix.of_apply, Gate.ofMatrix1, Matrix.submatrix_apply, Function.comp_apply,
    hadamard, WithLp.ofLp_smul, WithLp.ofLp_add,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket, PiLp.single_apply]
  have hemb : emb1 w 0 = w := rfl
  by_cases hoff : ∀ a : Fin n, a ∉ Set.range (emb1 w) → y a = z a
  · rw [if_pos hoff, hemb]
    have hy_eq : y = Function.update z w (y w) := by
      funext a
      by_cases haw : a = w
      · subst haw; simp
      · rw [Function.update_of_ne haw]; exact hoff a (by rintro ⟨i, hi⟩; exact haw hi.symm)
    cases hyw : y w
    · have hne : y ≠ Function.update z w true := by
        intro h; have := congrFun h w; simp [hyw] at this
      have heq : y = Function.update z w false := by rw [hy_eq, hyw]
      rw [if_pos heq, if_neg hne]
      cases z w <;> simp
    · have hne : y ≠ Function.update z w false := by
        intro h; have := congrFun h w; simp [hyw] at this
      have heq : y = Function.update z w true := by rw [hy_eq, hyw]
      rw [if_neg hne, if_pos heq]
      cases z w <;> simp
  · rw [if_neg hoff]
    have hne1 : y ≠ Function.update z w false := by
      intro h; apply hoff; intro a ha
      have haw : a ≠ w := fun h' => ha ⟨0, h'.symm⟩
      rw [h, Function.update_of_ne haw]
    have hne2 : y ≠ Function.update z w true := by
      intro h; apply hoff; intro a ha
      have haw : a ≠ w := fun h' => ha ⟨0, h'.symm⟩
      rw [h, Function.update_of_ne haw]
    rw [if_neg hne1, if_neg hne2]; simp

noncomputable def gateXCircuit {n : ℕ} (w : Fin n) : Circuit CliffordT n :=
  [gateH w] ++ List.replicate 4 (gateTApp w) ++ [gateH w]

lemma gateXCircuit_size {n : ℕ} (w : Fin n) : (gateXCircuit w).size = 6 := by
  simp [gateXCircuit, Circuit.size]

lemma act_gateX_ket {n : ℕ} (w : Fin n) (z : Qubits n) :
    act (gateXCircuit w).unitary (ket z) = ket (Function.update z w (!z w)) := by
  unfold gateXCircuit
  simp only [circuit_unitary_append, act_mul, act_gateH_ket, act_vsmul, act_vadd, act_gateZ_ket,
    Function.update_self, Bool.false_eq_true, ↓reduceIte, one_smul, Function.update_idem]
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    norm_cast
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  cases hzw : z w
  · ext y
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    linear_combination (ket (Function.update z w true) y * 2) * hsq
  · ext y
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Bool.not_true, ↓reduceIte]
    linear_combination (ket (Function.update z w false) y * 2) * hsq

noncomputable def cczCircuit {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Circuit CliffordT n :=
  [gateTApp a] ++ [gateTApp b] ++ [gateTApp c] ++
  [gateCNOT a b hab] ++ List.replicate 7 (gateTApp b) ++ [gateCNOT a b hab] ++
  [gateCNOT a c hac] ++ List.replicate 7 (gateTApp c) ++ [gateCNOT a c hac] ++
  [gateCNOT b c hbc] ++ List.replicate 7 (gateTApp c) ++ [gateCNOT b c hbc] ++
  [gateCNOT a c hac] ++ [gateCNOT b c hbc] ++ [gateTApp c] ++ [gateCNOT b c hbc] ++ [gateCNOT a c hac]

lemma cczCircuit_size {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (cczCircuit a b c hab hac hbc).size = 35 := by
  simp [cczCircuit, Circuit.size]

lemma act_ccz_ket {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (z : Qubits n) :
    act (cczCircuit a b c hab hac hbc).unitary (ket z) =
      (if z a && z b && z c then (-1 : ℂ) else 1) • ket z := by
  unfold cczCircuit
  simp only [circuit_unitary_append, act_mul, act_vsmul, act_gateT_ket, act_gateT_pow_ket, act_cnot_ket,
    smul_smul, Function.update_self, Function.update_of_ne hab, Function.update_of_ne hac,
    Function.update_of_ne hbc, Function.update_of_ne hab.symm, Function.update_of_ne hac.symm,
    Function.update_of_ne hbc.symm, Function.update_idem]
  have hxa : ∀ x y : Bool, xor (xor x y) y = x := by intro x y; cases x <;> cases y <;> rfl
  simp only [hxa]
  have hupd_b : Function.update z b (z b) = z := Function.update_eq_self b z
  have hupd_c : Function.update z c (z c) = z := Function.update_eq_self c z
  rw [hupd_b, hupd_c]
  congr 1
  cases z a <;> cases z b <;> cases z c <;> simp only [Bool.false_and, Bool.true_and,
    Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
    ↓reduceIte, Bool.false_eq_true, mul_one, one_mul]
  all_goals
    ring_nf
    rw [← Complex.exp_nat_mul]
    push_cast
    try (rw [show (16 : ℂ) * (Complex.I * ↑Real.pi * (1 / 4)) = (2 : ℕ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow])
    try (rw [show (4 : ℂ) * (Complex.I * ↑Real.pi * (1 / 4)) = ↑Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I])

noncomputable def toffoliCircuit {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Circuit CliffordT n :=
  [gateH c] ++ cczCircuit a b c hab hac hbc ++ [gateH c]

lemma toffoliCircuit_size {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (toffoliCircuit a b c hab hac hbc).size = 37 := by
  have h := cczCircuit_size a b c hab hac hbc
  simp only [toffoliCircuit, Circuit.size, List.length_append, List.length_cons, List.length_nil] at h ⊢
  omega

lemma act_toffoli_ket {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (z : Qubits n) :
    act (toffoliCircuit a b c hab hac hbc).unitary (ket z) =
      ket (Function.update z c (xor (z c) (z a && z b))) := by
  unfold toffoliCircuit
  simp only [circuit_unitary_append, act_mul, act_gateH_ket, act_vsmul, act_vadd, act_ccz_ket,
    Function.update_self, Function.update_of_ne hac, Function.update_of_ne hbc,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_smul, Function.update_idem]
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    norm_cast; rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  cases hza : z a <;> cases hzb : z b <;> cases hzc : z c <;>
  · ext y
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true]
    try (linear_combination (ket (Function.update z c false) y * 2) * hsq)
    try (linear_combination (ket (Function.update z c true) y * 2) * hsq)

noncomputable def flipPrefix {N : ℕ} : (k : ℕ) → (Fin k ↪ Fin N) → Circuit CliffordT N
  | 0, _ => []
  | k + 1, f => flipPrefix k (Fin.castSuccEmb.trans f) ++ gateXCircuit (f (Fin.last k))

lemma flipPrefix_size {N : ℕ} : ∀ (k : ℕ) (f : Fin k ↪ Fin N), (flipPrefix k f).size = 6 * k
  | 0, _ => by simp [flipPrefix, Circuit.size]
  | k + 1, f => by
    simp only [flipPrefix, circuit_size_append, flipPrefix_size k, gateXCircuit_size]
    omega

lemma act_flipPrefix_ket {N : ℕ} : ∀ (k : ℕ) (f : Fin k ↪ Fin N) (z : Qubits N),
    act (flipPrefix k f).unitary (ket z) =
      ket (fun w => if w ∈ Set.range f then !z w else z w)
  | 0, f, z => by
    simp [flipPrefix, Circuit.unitary, act_one]
  | k + 1, f, z => by
    simp only [flipPrefix, circuit_unitary_append, act_mul, act_flipPrefix_ket, act_gateX_ket]
    congr 1
    funext w
    by_cases hw : w = f (Fin.last k)
    · subst hw
      have hnot : f (Fin.last k) ∉ Set.range (Fin.castSuccEmb.trans f) := by
        rintro ⟨i, hi⟩
        have := f.injective hi
        exact Fin.castSucc_ne_last i this
      simp [Function.update_self, hnot]
    · rw [Function.update_of_ne hw]
      by_cases h1 : w ∈ Set.range (Fin.castSuccEmb.trans f)
      · have h2 : w ∈ Set.range f := by
          rcases h1 with ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩
        simp [h1, h2]
      · have h2 : w ∉ Set.range f := by
          rintro ⟨i, hi⟩
          refine Fin.lastCases (fun h => hw h.symm) (fun j h => h1 ⟨j, h⟩) i hi
        simp [h1, h2]

noncomputable def andLadderAux {m N : ℕ} (targets scratch : Fin m ↪ Fin N)
    (hdisj : ∀ i j : Fin m, targets i ≠ scratch j) :
    (k : ℕ) → (hk : k ≤ m) → Circuit CliffordT N
  | 0, _ => []
  | 1, hk => [gateCNOT (targets ⟨0, hk⟩) (scratch ⟨0, hk⟩) (hdisj _ _)]
  | k + 2, hk =>
    andLadderAux targets scratch hdisj (k + 1) (Nat.le_of_succ_le hk) ++
    toffoliCircuit (targets ⟨k + 1, hk⟩) (scratch ⟨k, Nat.lt_of_succ_lt hk⟩) (scratch ⟨k + 1, hk⟩)
      (hdisj _ _) (hdisj _ _) (fun h => by have := scratch.injective h; simp at this)

lemma andLadderAux_size {m N : ℕ} (targets scratch : Fin m ↪ Fin N)
    (hdisj : ∀ i j : Fin m, targets i ≠ scratch j) :
    ∀ (k : ℕ) (hk : k ≤ m), (andLadderAux targets scratch hdisj k hk).size ≤ 37 * k
  | 0, _ => by simp [andLadderAux, Circuit.size]
  | 1, hk => by simp [andLadderAux, Circuit.size]
  | k + 2, hk => by
    simp only [andLadderAux, circuit_size_append, toffoliCircuit_size]
    have ih := andLadderAux_size targets scratch hdisj (k + 1) (Nat.le_of_succ_le hk)
    omega

open Classical in
lemma act_andLadderAux_ket {m N : ℕ} (targets scratch : Fin m ↪ Fin N)
    (hdisj : ∀ i j : Fin m, targets i ≠ scratch j) :
    ∀ (k : ℕ) (hk : k ≤ m) (z : Qubits N),
      (∀ i : Fin m, z (scratch i) = false) →
      act (andLadderAux targets scratch hdisj k hk).unitary (ket z) =
        ket (fun w =>
          if h : ∃ i : Fin m, i.1 < k ∧ scratch i = w then
            decide (∀ j : Fin m, j.1 ≤ (Classical.choose h).1 → z (targets j) = true)
          else z w)
  | 0, _, z, _ => by
    simp [andLadderAux, Circuit.unitary, act_one]
  | 1, hk, z, hscr => by
    simp only [andLadderAux, act_cnot_ket]
    congr 1
    funext w
    by_cases hw : w = scratch ⟨0, hk⟩
    · subst hw
      have hex : ∃ i : Fin m, i.1 < 1 ∧ scratch i = scratch ⟨0, hk⟩ := ⟨⟨0, hk⟩, by simp, rfl⟩
      rw [Function.update_self, dif_pos hex, hscr ⟨0, hk⟩, Bool.false_xor]
      have hch : Classical.choose hex = ⟨0, hk⟩ := scratch.injective (Classical.choose_spec hex).2
      rw [hch]
      cases h0 : z (targets ⟨0, hk⟩)
      · symm; rw [decide_eq_false_iff_not]; intro h; have := h ⟨0, hk⟩ le_rfl; simp [h0] at this
      · symm; rw [decide_eq_true_eq]; intro j hj
        have : j = ⟨0, hk⟩ := by apply Fin.ext; exact Nat.eq_zero_of_le_zero hj
        subst this; exact h0
    · rw [Function.update_of_ne hw]
      have hnot : ¬ ∃ i : Fin m, i.1 < 1 ∧ scratch i = w := by
        rintro ⟨i, hi, rfl⟩
        have : i = ⟨0, hk⟩ := by apply Fin.ext; simp; omega
        subst this; exact hw rfl
      rw [dif_neg hnot]
  | k + 2, hk, z, hscr => by
    simp only [andLadderAux, circuit_unitary_append, act_mul,
      act_andLadderAux_ket targets scratch hdisj (k + 1) (Nat.le_of_succ_le hk) z hscr,
      act_toffoli_ket]
    congr 1
    funext w
    by_cases hw : w = scratch ⟨k + 1, hk⟩
    · subst hw
      have hnot_old : ¬ ∃ i : Fin m, i.1 < k + 1 ∧ scratch i = scratch ⟨k + 1, hk⟩ := by
        rintro ⟨i, hi, heq⟩
        have := scratch.injective heq
        have : i.1 = k + 1 := congrArg Fin.val this
        omega
      have hex_prev : ∃ i : Fin m, i.1 < k + 1 ∧ scratch i = scratch ⟨k, Nat.lt_of_succ_lt hk⟩ :=
        ⟨⟨k, Nat.lt_of_succ_lt hk⟩, by simp, rfl⟩
      have hnot_t : ¬ ∃ i : Fin m, i.1 < k + 1 ∧ scratch i = targets ⟨k + 1, hk⟩ := by
        rintro ⟨i, _, heq⟩; exact hdisj _ _ heq.symm
      have hex_new : ∃ i : Fin m, i.1 < k + 2 ∧ scratch i = scratch ⟨k + 1, hk⟩ :=
        ⟨⟨k + 1, hk⟩, by simp, rfl⟩
      rw [Function.update_self, dif_neg hnot_old, dif_pos hex_prev, dif_neg hnot_t, dif_pos hex_new,
        hscr ⟨k + 1, hk⟩, Bool.false_xor]
      have hch_prev : Classical.choose hex_prev = ⟨k, Nat.lt_of_succ_lt hk⟩ :=
        scratch.injective (Classical.choose_spec hex_prev).2
      have hch_new : Classical.choose hex_new = ⟨k + 1, hk⟩ :=
        scratch.injective (Classical.choose_spec hex_new).2
      rw [hch_prev, hch_new]
      by_cases hall : ∀ j : Fin m, j.1 ≤ k + 1 → z (targets j) = true
      · rw [decide_eq_true hall]
        have h1 : z (targets ⟨k + 1, hk⟩) = true := hall ⟨k + 1, hk⟩ le_rfl
        have h2 : ∀ j : Fin m, j.1 ≤ k → z (targets j) = true := fun j hj => hall j (by omega)
        rw [h1, decide_eq_true h2]; rfl
      · rw [decide_eq_false hall]
        by_cases h1 : z (targets ⟨k + 1, hk⟩) = true
        · have h2 : ¬ ∀ j : Fin m, j.1 ≤ k → z (targets j) = true := by
            intro h2; apply hall; intro j hj
            by_cases hjk : j.1 ≤ k
            · exact h2 j hjk
            · have : j = ⟨k + 1, hk⟩ := by apply Fin.ext; simp; omega
              subst this; exact h1
          rw [h1, decide_eq_false h2]; rfl
        · have hf : z (targets ⟨k + 1, hk⟩) = false := Bool.eq_false_iff.mpr h1
          rw [hf]; rfl
    · rw [Function.update_of_ne hw]
      by_cases hex_old : ∃ i : Fin m, i.1 < k + 1 ∧ scratch i = w
      · have hex_new : ∃ i : Fin m, i.1 < k + 2 ∧ scratch i = w := by
          rcases hex_old with ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
        rw [dif_pos hex_old, dif_pos hex_new]
        have hch : Classical.choose hex_old = Classical.choose hex_new :=
          scratch.injective ((Classical.choose_spec hex_old).2.trans (Classical.choose_spec hex_new).2.symm)
        rw [hch]
      · have hnot_new : ¬ ∃ i : Fin m, i.1 < k + 2 ∧ scratch i = w := by
          rintro ⟨i, hi, rfl⟩
          by_cases hik : i.1 < k + 1
          · exact hex_old ⟨i, hik, rfl⟩
          · have : i = ⟨k + 1, hk⟩ := by apply Fin.ext; simp; omega
            subst this; exact hw rfl
        rw [dif_neg hex_old, dif_neg hnot_new]

noncomputable def reflZeroCircuit {m N : ℕ} (hm : 1 ≤ m) (targets scratch : Fin m ↪ Fin N)
    (hdisj : ∀ i j : Fin m, targets i ≠ scratch j) : Circuit CliffordT N :=
  let c_flip := flipPrefix m targets
  let c_and := andLadderAux targets scratch hdisj m le_rfl
  let c_z := List.replicate 4 (gateTApp (scratch ⟨m - 1, by omega⟩))
  c_flip ++ c_and ++ c_z ++ adjointCircuit c_and ++ c_flip

lemma reflZeroCircuit_size {m N : ℕ} (hm : 1 ≤ m) (targets scratch : Fin m ↪ Fin N)
    (hdisj : ∀ i j : Fin m, targets i ≠ scratch j) :
    (reflZeroCircuit hm targets scratch hdisj).size ≤ 310 * m + 4 := by
  unfold reflZeroCircuit
  dsimp only
  have h0 := flipPrefix_size m targets
  have h1 := andLadderAux_size targets scratch hdisj m le_rfl
  have h2 := adjointCircuit_size (andLadderAux targets scratch hdisj m le_rfl)
  simp only [Circuit.size, List.length_append, List.length_replicate] at h0 h1 h2 ⊢
  omega

open Classical in
lemma act_reflZeroCircuit_ket {m N : ℕ} (hm : 1 ≤ m) (targets scratch : Fin m ↪ Fin N)
    (hdisj : ∀ i j : Fin m, targets i ≠ scratch j) (z : Qubits N)
    (hscr : ∀ i : Fin m, z (scratch i) = false) :
    act (reflZeroCircuit hm targets scratch hdisj).unitary (ket z) =
      (if ∀ i : Fin m, z (targets i) = false then (-1 : ℂ) else 1) • ket z := by
  unfold reflZeroCircuit
  simp only [circuit_unitary_append, act_mul]
  let z₁ : Qubits N := fun w => if w ∈ Set.range targets then !z w else z w
  have hz₁_scr : ∀ i : Fin m, z₁ (scratch i) = false := by
    intro i
    dsimp [z₁]
    have hnot : scratch i ∉ Set.range targets := by
      rintro ⟨j, hj⟩; exact hdisj j i hj
    rw [if_neg hnot, hscr i]
  rw [act_flipPrefix_ket]
  change act (flipPrefix m targets).unitary
    (act (adjointCircuit (andLadderAux targets scratch hdisj m le_rfl)).unitary
      (act (Circuit.unitary (List.replicate 4 (gateTApp (scratch ⟨m - 1, by omega⟩))))
        (act (andLadderAux targets scratch hdisj m le_rfl).unitary (ket z₁)))) = _
  rw [act_andLadderAux_ket targets scratch hdisj m le_rfl z₁ hz₁_scr, act_gateZ_ket]
  have hex : ∃ i : Fin m, i.1 < m ∧ scratch i = scratch ⟨m - 1, by omega⟩ :=
    ⟨⟨m - 1, by omega⟩, by simp; omega, rfl⟩
  have hch : Classical.choose hex = ⟨m - 1, by omega⟩ :=
    scratch.injective (Classical.choose_spec hex).2
  have hcond : (if h : ∃ i : Fin m, i.1 < m ∧ scratch i = scratch ⟨m - 1, by omega⟩ then
      decide (∀ j : Fin m, j.1 ≤ (Classical.choose h).1 → z₁ (targets j) = true)
    else z₁ (scratch ⟨m - 1, by omega⟩)) = decide (∀ i : Fin m, z (targets i) = false) := by
    rw [dif_pos hex, hch]
    congr 1
    ext
    constructor
    · intro h i
      have hi := h i (by simp; omega)
      dsimp [z₁] at hi
      rw [if_pos ⟨i, rfl⟩] at hi
      cases hzi : z (targets i) <;> simp_all
    · intro h i _
      dsimp [z₁]
      rw [if_pos ⟨i, rfl⟩, h i]; rfl
  rw [hcond, act_vsmul, act_vsmul]
  rw [← act_andLadderAux_ket targets scratch hdisj m le_rfl z₁ hz₁_scr,
    adjointCircuit_unitary, ← act_mul, ← act_mul, Matrix.mul_assoc,
    Matrix.mem_unitaryGroup_iff'.mp (circuit_unitary_mem_unitaryGroup _), Matrix.mul_one,
    act_flipPrefix_ket]
  have hz₂ : (fun w => if w ∈ Set.range targets then !z₁ w else z₁ w) = z := by
    funext w
    dsimp [z₁]
    split_ifs <;> simp
  rw [hz₂]
  by_cases hall : ∀ i : Fin m, z (targets i) = false
  · simp [hall]
  · simp [hall]

/-! ### Part 6: `padZero` lifting and final assembly of `theorem_3` -/

lemma padZero_zeroKet (k s : ℕ) : padZero s (zeroKet k) = zeroKet (k + s) := by
  ext z
  simp only [padZero, zeroKet, ket, PiLp.single_apply, WithLp.ofLp_toLp]
  by_cases hz : z = (fun _ => false)
  · subst hz; simp
  · rw [if_neg hz]
    by_cases h2 : ∀ i : Fin s, z (Fin.natAdd k i) = false
    · rw [if_pos h2, mul_one]
      have h1 : (fun i : Fin k => z (Fin.castAdd s i)) ≠ (fun _ => false) := by
        intro h; apply hz; funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · exact congrFun h j
        · exact h2 j
      rw [if_neg h1]
    · rw [if_neg h2, mul_zero]

lemma padZero_ket {k : ℕ} (s : ℕ) (x : Qubits k) :
    padZero s (ket x) = ket (Fin.append x (fun _ : Fin s => false)) := by
  ext z
  simp only [padZero, ket, PiLp.single_apply, WithLp.ofLp_toLp]
  by_cases hz : z = Fin.append x (fun _ : Fin s => false)
  · subst hz
    simp [Fin.append_left, Fin.append_right]
  · rw [if_neg hz]
    by_cases h2 : ∀ i : Fin s, z (Fin.natAdd k i) = false
    · rw [if_pos h2, mul_one]
      have h1 : (fun i : Fin k => z (Fin.castAdd s i)) ≠ x := by
        intro h; apply hz; funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp [Fin.append_left, ← congrFun h j]
        · simp [Fin.append_right, h2 j]
      rw [if_neg h1]
    · rw [if_neg h2, mul_zero]

lemma padZero_add {k : ℕ} (s : ℕ) (u v : EuclideanSpace ℂ (Qubits k)) :
    padZero s (u + v) = padZero s u + padZero s v := by
  ext z; simp only [padZero, WithLp.ofLp_toLp, WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> ring

lemma padZero_smul {k : ℕ} (s : ℕ) (c : ℂ) (u : EuclideanSpace ℂ (Qubits k)) :
    padZero s (c • u) = c • padZero s u := by
  ext z; simp [padZero]

lemma padZero_sum {ι : Type*} {k : ℕ} (s : ℕ) (t : Finset ι) (f : ι → EuclideanSpace ℂ (Qubits k)) :
    padZero s (∑ i ∈ t, f i) = ∑ i ∈ t, padZero s (f i) := by
  ext z; simp [padZero]

lemma vec_eq_sum_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : EuclideanSpace ℂ ι) :
    ψ = ∑ x : ι, ψ x • ket x := by
  ext y
  simp [ket, Pi.single_apply]

lemma act_sum {ι κ : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (t : Finset κ)
    (f : κ → EuclideanSpace ℂ ι) :
    act A (∑ i ∈ t, f i) = ∑ i ∈ t, act A (f i) := by
  ext y
  simp [act, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma act_padZero_embedOp {k s : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (ψ : EuclideanSpace ℂ (Qubits k)) :
    act (embedOp M (Fin.castAddEmb s)) (padZero s ψ) = padZero s (act M ψ) := by
  ext z
  simp only [act, padZero, embedOp, Matrix.mulVec, dotProduct, Matrix.of_apply, WithLp.ofLp_toLp]
  let e : Qubits (k + s) ≃ Qubits k × Qubits s :=
    { toFun := fun w => (fun i => w (Fin.castAdd s i), fun i => w (Fin.natAdd k i))
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun w => by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]
      right_inv := fun ⟨x, y⟩ => by ext i <;> simp [Fin.append_left, Fin.append_right] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  by_cases hz : ∀ i : Fin s, z (Fin.natAdd k i) = false
  · rw [if_pos hz, mul_one]
    apply Finset.sum_congr rfl
    intro x _
    have hinner : ∀ y : Qubits s,
        (if ∀ a : Fin (k + s), a ∉ Set.range (Fin.castAddEmb s) → z a = Fin.append x y a then
          M (z ∘ Fin.castAddEmb s) (Fin.append x y ∘ Fin.castAddEmb s) else 0) *
        (ψ (fun i => Fin.append x y (Fin.castAdd s i)) *
          if ∀ i : Fin s, Fin.append x y (Fin.natAdd k i) = false then 1 else 0) =
        if y = (fun _ => false) then M (fun i => z (Fin.castAdd s i)) x * ψ x else 0 := by
      intro y
      simp only [Fin.append_left, Fin.append_right]
      by_cases hy : y = (fun _ => false)
      · subst hy
        have hoff : ∀ a : Fin (k + s), a ∉ Set.range (Fin.castAddEmb s) →
            z a = Fin.append x (fun _ => false) a := by
          intro a ha
          by_cases hlt : a.1 < k
          · exact absurd ⟨⟨a.1, hlt⟩, Fin.ext rfl⟩ ha
          · have haeq : a = Fin.natAdd k ⟨a.1 - k, by omega⟩ := Fin.ext (by simp; omega)
            rw [haeq, Fin.append_right, hz]
        rw [if_pos hoff, if_pos (fun _ => rfl), if_pos rfl, mul_one]
        congr 1
        congr 1
        funext i
        simp [Fin.castAddEmb_apply, Fin.append_left]
      · have hnot : ¬ ∀ i : Fin s, y i = false := fun h => hy (funext h)
        rw [if_neg hnot, if_neg hy, mul_zero, mul_zero]
    dsimp only [e, Equiv.coe_fn_symm_mk]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq' Finset.univ (fun _ : Fin s => false)]
    simp
  · rw [if_neg hz, mul_zero]
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro y _
    dsimp only [e]
    by_cases hy : ∀ i : Fin s, y i = false
    · have hnot : ¬ ∀ a : Fin (k + s), a ∉ Set.range (Fin.castAddEmb s) →
          z a = Fin.append x y a := by
        intro h; apply hz; intro j
        have hj : Fin.natAdd k j ∉ Set.range (Fin.castAddEmb s) := by
          rintro ⟨i, hi⟩
          have : i.1 = k + j.1 := congrArg Fin.val hi
          omega
        have := h (Fin.natAdd k j) hj
        simp [Fin.append_right, hy j] at this
        exact this
      dsimp only [e, Equiv.coe_fn_symm_mk]
      rw [if_neg hnot, zero_mul]
    · dsimp only [e, Equiv.coe_fn_symm_mk]
      simp only [Fin.append_right]
      rw [if_neg hy, mul_zero, mul_zero]

lemma act_reflZeroCircuit_padZero {m k s : ℕ} (hm : 1 ≤ m)
    (targets : Fin m ↪ Fin k) (scratch : Fin m ↪ Fin s) (ψ : EuclideanSpace ℂ (Qubits k)) :
    let hdisj : ∀ i j : Fin m, (targets.trans (Fin.castAddEmb s)) i ≠ (scratch.trans (Fin.natAddEmb k)) j := by
      intro i j h
      have hval : (targets i).1 = k + (scratch j).1 := congrArg Fin.val h
      omega
    let P : Matrix (Qubits k) (Qubits k) ℂ :=
      Matrix.diagonal fun x => if ∀ i : Fin m, x (targets i) = false then 1 else 0
    act (reflZeroCircuit hm (targets.trans (Fin.castAddEmb s)) (scratch.trans (Fin.natAddEmb k)) hdisj).unitary
        (padZero s ψ) =
      padZero s (act (1 - (2 : ℂ) • P) ψ) := by
  intro hdisj P
  conv_lhs => rw [vec_eq_sum_ket ψ, padZero_sum, act_sum]
  conv_rhs => rw [vec_eq_sum_ket ψ, act_sum, padZero_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [padZero_smul, act_vsmul, act_vsmul, padZero_smul]
  congr 1
  rw [padZero_ket, act_reflZeroCircuit_ket]
  · simp only [Function.Embedding.trans_apply, Fin.castAddEmb_apply, Fin.append_left]
    rw [← padZero_ket, ← padZero_smul]
    congr 1
    rw [act_sub, act_one, act_smul]
    ext y
    simp only [P, act, Matrix.mulVec_diagonal, ket, PiLp.single_apply, WithLp.ofLp_smul,
      WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    by_cases hyx : y = x
    · subst hyx
      by_cases hall : ∀ i : Fin m, y (targets i) = false <;> simp [hall] <;> ring
    · simp [hyx]
  · intro i
    simp [Fin.append_right]

lemma padZero_comp {n a b : ℕ} (ψ : EuclideanSpace ℂ (Qubits n)) :
    padZero b (padZero a ψ) =
      WithLp.toLp 2 (fun z : Qubits ((n + a) + b) =>
        padZero (a + b) ψ (fun i : Fin (n + (a + b)) => z (Fin.cast (Nat.add_assoc n a b).symm i))) := by
  ext z
  simp only [padZero, WithLp.ofLp_toLp]
  have h1 : (fun i : Fin n => z (Fin.castAdd b (Fin.castAdd a i))) =
      (fun i : Fin n => z (Fin.cast (Nat.add_assoc n a b).symm (Fin.castAdd (a + b) i))) := by
    funext i; exact congrArg z (Fin.ext rfl)
  rw [h1, mul_assoc]
  congr 1
  by_cases ha : ∀ i : Fin a, z (Fin.castAdd b (Fin.natAdd n i)) = false
  · by_cases hb : ∀ i : Fin b, z (Fin.natAdd (n + a) i) = false
    · have hab : ∀ i : Fin (a + b),
          z (Fin.cast (Nat.add_assoc n a b).symm (Fin.natAdd n i)) = false := by
        intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · convert ha j using 2; apply Fin.ext; simp
        · convert hb j using 2; apply Fin.ext; simp; omega
      simp [ha, hb, hab]
    · have hnot : ¬ ∀ i : Fin (a + b),
          z (Fin.cast (Nat.add_assoc n a b).symm (Fin.natAdd n i)) = false := by
        intro h; apply hb; intro j
        convert h (Fin.natAdd a j) using 2; apply Fin.ext; simp; omega
      simp [ha, hb, hnot]
  · have hnot : ¬ ∀ i : Fin (a + b),
        z (Fin.cast (Nat.add_assoc n a b).symm (Fin.natAdd n i)) = false := by
      intro h; apply ha; intro j
      convert h (Fin.castAdd b j) using 2; apply Fin.ext; simp
    simp [ha, hnot]

lemma norm_sub_padZero_cast {n a b : ℕ} (u v : EuclideanSpace ℂ (Qubits ((n + a) + b)))
    (e : Fin (n + (a + b)) ≃ Fin ((n + a) + b)) :
    ‖u - v‖ =
      ‖WithLp.toLp 2 (fun z : Qubits (n + (a + b)) => u (z ∘ e.symm)) -
       WithLp.toLp 2 (fun z : Qubits (n + (a + b)) => v (z ∘ e.symm))‖ := by
  have hsq : ‖u - v‖ ^ 2 =
      ‖WithLp.toLp 2 (fun z : Qubits (n + (a + b)) => u (z ∘ e.symm)) -
       WithLp.toLp 2 (fun z : Qubits (n + (a + b)) => v (z ∘ e.symm))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let eqv : Qubits (n + (a + b)) ≃ Qubits ((n + a) + b) := Equiv.piCongrLeft' (fun _ => Bool) e
    rw [← Equiv.sum_comp eqv]
    apply Finset.sum_congr rfl
    intro z _
    rfl
  nlinarith [norm_nonneg (u - v),
    norm_nonneg (WithLp.toLp 2 (fun z : Qubits (n + (a + b)) => u (z ∘ e.symm)) -
      WithLp.toLp 2 (fun z : Qubits (n + (a + b)) => v (z ∘ e.symm)))]

lemma rot_mem_unitaryGroup (θ : ℝ) :
    (rot θ).submatrix (fun b : Qubits 1 => b 0) (fun b => b 0) ∈
      Matrix.unitaryGroup (Qubits 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y z
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, Matrix.one_apply, rot, Matrix.diagonal_apply]
  let e : Qubits 1 ≃ Bool :=
    { toFun := fun x => x 0, invFun := fun b _ => b,
      left_inv := fun x => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
  have hsum : ∑ j : Qubits 1,
      (if y 0 = j 0 then if y 0 = true then Complex.exp ((θ : ℂ) * Complex.I) else 1 else 0) *
      star (if z 0 = j 0 then if z 0 = true then Complex.exp ((θ : ℂ) * Complex.I) else 1 else 0) =
      ∑ b : Bool,
      (if y 0 = b then if y 0 = true then Complex.exp ((θ : ℂ) * Complex.I) else 1 else 0) *
      star (if z 0 = b then if z 0 = true then Complex.exp ((θ : ℂ) * Complex.I) else 1 else 0) :=
    Equiv.sum_comp e (fun b =>
      (if y 0 = b then if y 0 = true then Complex.exp ((θ : ℂ) * Complex.I) else 1 else 0) *
      star (if z 0 = b then if z 0 = true then Complex.exp ((θ : ℂ) * Complex.I) else 1 else 0))
  rw [hsum, Fintype.sum_bool]
  by_cases hyz : y = z
  · subst hyz
    rw [if_pos rfl]
    cases y 0
    · simp
    · simp only [↓reduceIte, Bool.true_eq_false, zero_mul, add_zero]
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      simp [Complex.conj_ofReal, Complex.conj_I]
  · rw [if_neg hyz]
    have h0 : y 0 ≠ z 0 := fun h => hyz (funext fun i => by fin_cases i; exact h)
    cases hy : y 0 <;> cases hz : z 0 <;> simp_all

lemma frobNorm_eq_sqrt {α β : Type*} [Fintype α] [Fintype β] (X : Matrix α β ℂ) :
    frobNorm X = Real.sqrt (∑ u : α, ∑ x : β, ‖X u x‖ ^ 2) := by
  dsimp [frobNorm]
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
  norm_cast

lemma col_norm_le_frobNorm {α β : Type*} [Fintype α] [Fintype β]
    (X : Matrix α β ℂ) (x₀ : β) :
    Real.sqrt (∑ u : α, ‖X u x₀‖ ^ 2) ≤ frobNorm X := by
  rw [frobNorm_eq_sqrt]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun u _ => ?_)
  exact Finset.single_le_sum (f := fun x => ‖X u x‖ ^ 2) (fun x _ => sq_nonneg _) (Finset.mem_univ x₀)

lemma entry_norm_le_frobNorm {α β : Type*} [Fintype α] [Fintype β]
    (X : Matrix α β ℂ) (u₀ : α) (x₀ : β) :
    ‖X u₀ x₀‖ ≤ frobNorm X := by
  rw [← Real.sqrt_sq (norm_nonneg _), frobNorm_eq_sqrt]
  refine Real.sqrt_le_sqrt ?_
  calc ‖X u₀ x₀‖ ^ 2
      ≤ ∑ u : α, ‖X u x₀‖ ^ 2 :=
        Finset.single_le_sum (f := fun u => ‖X u x₀‖ ^ 2) (fun u _ => sq_nonneg _) (Finset.mem_univ u₀)
    _ ≤ ∑ u : α, ∑ x : β, ‖X u x‖ ^ 2 :=
        Finset.sum_le_sum fun u _ =>
          Finset.single_le_sum (f := fun x => ‖X u x‖ ^ 2) (fun x _ => sq_nonneg _) (Finset.mem_univ x₀)

lemma rot_mul_hadamard_mem_unitaryGroup (θ : ℝ) :
    (Gate.ofMatrix1 (rot θ * hadamard)).mat ∈ Matrix.unitaryGroup (Qubits 1) ℂ := by
  let U_h : Matrix (Qubits 1) (Qubits 1) ℂ :=
    hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b => b 0)
  have hUh : U_h ∈ Matrix.unitaryGroup (Qubits 1) ℂ :=
    CliffordT_gate_unitary (by simp [CliffordT] : Gate.ofMatrix1 hadamard ∈ CliffordT)
  have hmul : (Gate.ofMatrix1 (rot θ * hadamard)).mat =
      (rot θ).submatrix (fun b : Qubits 1 => b 0) (fun b => b 0) * U_h := by
    change (rot θ * hadamard).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) = _
    ext y z
    change (rot θ * hadamard) (y 0) (z 0) =
      ∑ x : Qubits 1, rot θ (y 0) (x 0) * hadamard (x 0) (z 0)
    rw [Matrix.mul_apply]
    let e : Qubits 1 ≃ Bool :=
      { toFun := fun x => x 0, invFun := fun b _ => b,
        left_inv := fun x => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
    exact (Equiv.sum_comp e (fun b => rot θ (y 0) b * hadamard b (z 0))).symm
  rw [hmul]
  exact Submonoid.mul_mem _ (rot_mem_unitaryGroup θ) hUh

lemma prepare_gradState_direct_kmm (A_kmm : ℝ) (hA : 0 < A_kmm)
    (hKMM : ∀ U : Matrix (Qubits 1) (Qubits 1) ℂ,
      U ∈ Matrix.unitaryGroup (Qubits 1) ℂ →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ c : Circuit CliffordT (1 + 2),
        frobNorm (initializedMap c.unitary - idealMap U 2) ≤ ε ∧
        (c.size : ℝ) ≤ A_kmm * (Real.log (1 / ε) / Real.log 2 + 1))
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ c : Circuit CliffordT (n + 2),
      (c.size : ℝ) ≤ (n : ℝ) * (A_kmm * (Real.log ((n : ℝ) * (2 : ℝ) ^ n) / Real.log 2 + 1)) ∧
      ‖act c.unitary (zeroKet (n + 2)) - padZero 2 (gradState n)‖ ≤ ((1 : ℝ) / 2) ^ n := by
  let δ : ℝ := ((1 : ℝ) / 2) ^ n / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le1 : δ ≤ 1 := by
    dsimp [δ]
    have hp : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_le_one_of_le₀ (le_trans hp hn1) (by positivity)
  have hinvδ : 1 / δ = (n : ℝ) * (2 : ℝ) ^ n := by
    dsimp [δ]
    rw [one_div_div, div_eq_mul_inv, one_div, inv_pow, inv_inv]
  let partialGrad : (k : ℕ) → EuclideanSpace ℂ (Qubits n) := fun k =>
    WithLp.toLp 2 fun x =>
      (∏ j : Fin n, if j.1 < k then resourceVec (Real.pi / 2 ^ (j : ℕ)) (x j) else
        if x j = false then 1 else 0)
  have hnorm_pg : ∀ (k : ℕ), ‖partialGrad k‖ = 1 := by
    intro k
    have hsq : ‖partialGrad k‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ x : Qubits n, ‖partialGrad k x‖ ^ 2 =
          ∏ j : Fin n, if j.1 < k then (1 / 2 : ℝ) else if x j = false then 1 else 0 := by
        intro x
        simp only [partialGrad, norm_prod]
        rw [← Finset.prod_pow]
        apply Finset.prod_congr rfl
        intro j _
        split_ifs with hj hx
        · unfold resourceVec rot plusVec
          simp only [Matrix.mulVec_diagonal]
          cases x j
          · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
          · simp only [↓reduceIte, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_inv,
              Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
        · simp
        · simp
      simp_rw [hcoord]
      have hprod := Fintype.prod_sum (fun (j : Fin n) (b : Bool) =>
        if j.1 < k then (1 / 2 : ℝ) else if b = false then 1 else 0)
      rw [← hprod]
      apply Finset.prod_eq_one
      intro j _
      split_ifs <;> simp <;> norm_num
    nlinarith [norm_nonneg (partialGrad k)]
  have hstep : ∀ (k : ℕ), k ≤ n →
      ∃ c : Circuit CliffordT (n + 2),
        (c.size : ℝ) ≤ (k : ℝ) * (A_kmm * (Real.log (1 / δ) / Real.log 2 + 1)) ∧
        ‖act c.unitary (zeroKet (n + 2)) - padZero 2 (partialGrad k)‖ ≤ (k : ℝ) * δ := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], by simp [Circuit.size], ?_⟩
      have hpg0 : partialGrad 0 = zeroKet n := by
        ext x
        simp only [partialGrad, zeroKet, ket, PiLp.single_apply, Nat.not_lt_zero, ↓reduceIte]
        by_cases hx : x = (fun _ => false)
        · subst hx; simp
        · rw [if_neg hx]
          have hex : ∃ j : Fin n, x j ≠ false := by
            by_contra hall; push Not at hall; exact hx (funext hall)
          rcases hex with ⟨j, hj⟩
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
      rw [hpg0, padZero_zeroKet]
      simp only [Circuit.unitary, List.map_nil, List.reverse_nil, List.prod_nil, act_one,
        sub_self, norm_zero, Nat.cast_zero, zero_mul, le_refl]
    | succ m ih =>
      intro hmn
      rcases ih (Nat.le_of_succ_le hmn) with ⟨c_m, hsize_m, herr_m⟩
      let w : Fin n := ⟨m, hmn⟩
      let U_m : Matrix (Qubits 1) (Qubits 1) ℂ :=
        (Gate.ofMatrix1 (rot (Real.pi / 2 ^ m) * hadamard)).mat
      rcases hKMM U_m (rot_mul_hadamard_mem_unitaryGroup _) δ hδ_pos hδ_le1 with
        ⟨c_rot, hrot_approx, hrot_size⟩
      let emb3 : Fin (1 + 2) ↪ Fin (n + 2) :=
        ⟨fun i => if i.1 = 0 then Fin.castAdd 2 w else Fin.natAdd n ⟨i.1 - 1, by omega⟩,
         fun i j h => by
           fin_cases i <;> fin_cases j <;> simp at h ⊢
           all_goals (have := congrArg Fin.val h; dsimp at this; omega)⟩
      let c_new : Circuit CliffordT (n + 2) := c_m ++ embedCircuit c_rot emb3
      refine ⟨c_new, ?_, ?_⟩
      · have hs : c_new.size = c_m.size + c_rot.size := by
          rw [circuit_size_append, embedCircuit_size]
        rw [hs]; push_cast; linarith
      · have hU_rot : (embedCircuit c_rot emb3).unitary ∈ Matrix.unitaryGroup (Qubits (n + 2)) ℂ :=
          circuit_unitary_mem_unitaryGroup _
        have h1 : ‖act c_new.unitary (zeroKet (n + 2)) -
            act (embedOp c_rot.unitary emb3) (padZero 2 (partialGrad m))‖ ≤ (m : ℝ) * δ := by
          have heq : act c_new.unitary (zeroKet (n + 2)) -
              act (embedOp c_rot.unitary emb3) (padZero 2 (partialGrad m)) =
              act (embedOp c_rot.unitary emb3)
                (act c_m.unitary (zeroKet (n + 2)) - padZero 2 (partialGrad m)) := by
            simp only [c_new, circuit_unitary_append, embedCircuit_unitary, act_vsub, act_mul]
          rw [heq, act_norm_of_mem_unitaryGroup (by rw [← embedCircuit_unitary]; exact hU_rot)]
          exact herr_m
        have h2 : ‖act (embedOp c_rot.unitary emb3) (padZero 2 (partialGrad m)) -
            padZero 2 (partialGrad (m + 1))‖ ≤ δ := by
          let Rest := {a : Fin n // a ≠ w}
          have hemb3 : ∀ i : Fin (1 + 2),
              emb3 i = if i.1 = 0 then Fin.castAdd 2 w else Fin.natAdd n ⟨i.1 - 1, by omega⟩ :=
            fun _ => rfl
          let ew : Fin (1 + 2) ⊕ Rest ≃ Fin (n + 2) :=
            { toFun := fun s => match s with
                | Sum.inl i => emb3 i
                | Sum.inr a => Fin.castAdd 2 a.1
              invFun := fun q =>
                if h : q.1 < n then
                  if hqw : (⟨q.1, h⟩ : Fin n) = w then Sum.inl 0 else Sum.inr ⟨⟨q.1, h⟩, hqw⟩
                else Sum.inl ⟨q.1 - n + 1, by omega⟩
              left_inv := fun s => by
                rcases s with i | a
                · fin_cases i
                  · simp [emb3, w.isLt]
                  · simp [emb3]
                  · simp [emb3]
                · have hne : a.1 ≠ w := a.2
                  have halt : (Fin.castAdd 2 a.1).1 < n := a.1.isLt
                  simp [halt, hne]
              right_inv := fun q => by
                dsimp only
                by_cases h : q.1 < n
                · by_cases hqw : (⟨q.1, h⟩ : Fin n) = w
                  · rw [dif_pos h, dif_pos hqw]
                    dsimp only
                    rw [hemb3 0, if_pos (by simp : (0 : Fin (1 + 2)).1 = 0)]
                    exact Fin.ext (congrArg Fin.val hqw).symm
                  · rw [dif_pos h, dif_neg hqw]
                    exact Fin.ext rfl
                · rw [dif_neg h]
                  dsimp only
                  rw [hemb3]
                  dsimp only
                  rw [if_neg (by omega : q.1 - n + 1 ≠ 0)]
                  apply Fin.ext
                  dsimp only [Fin.natAdd]
                  omega }
          let e : Qubits (n + 2) ≃ Qubits (1 + 2) × (Rest → Bool) :=
            { toFun := fun z => (fun i => z (ew (Sum.inl i)), fun a => z (ew (Sum.inr a)))
              invFun := fun p q => match ew.symm q with
                | Sum.inl i => p.1 i
                | Sum.inr a => p.2 a
              left_inv := fun z => by
                funext q
                dsimp only
                cases hq : ew.symm q with
                | inl i =>
                  have heq := congrArg ew hq
                  rw [ew.apply_symm_apply] at heq
                  dsimp only
                  exact congrArg z heq.symm
                | inr a =>
                  have heq := congrArg ew hq
                  rw [ew.apply_symm_apply] at heq
                  dsimp only
                  exact congrArg z heq.symm
              right_inv := fun ⟨u, r⟩ => by
                ext i
                · simp [ew.symm_apply_apply]
                · simp [ew.symm_apply_apply] }
          let α : (Rest → Bool) → ℂ := fun r =>
            ∏ j : Rest, if j.1.1 < m then resourceVec (Real.pi / 2 ^ (j.1 : ℕ)) (r j) else
              if r j = false then 1 else 0
          have hpg_m_fiber : ∀ (u' : Qubits (1 + 2)) (r : Rest → Bool),
              padZero 2 (partialGrad m) (e.symm (u', r)) =
                if u' = (fun _ => false) then α r else 0 := by
            intro u' r
            have hdata_w : e.symm (u', r) (Fin.castAdd 2 w) = u' 0 := by
              have h1 : ew (Sum.inl 0) = Fin.castAdd 2 w := rfl
              simp [e, ← h1, ew.symm_apply_apply]
            have hanc0 : e.symm (u', r) (Fin.natAdd n 0) = u' 1 := by
              have h1 : ew (Sum.inl 1) = Fin.natAdd n 0 := rfl
              simp [e, ← h1, ew.symm_apply_apply]
            have hanc1 : e.symm (u', r) (Fin.natAdd n 1) = u' 2 := by
              have h1 : ew (Sum.inl 2) = Fin.natAdd n 1 := rfl
              simp [e, ← h1, ew.symm_apply_apply]
            have hrest : ∀ j : Rest, e.symm (u', r) (Fin.castAdd 2 j.1) = r j := by
              intro j
              have h1 : ew (Sum.inr j) = Fin.castAdd 2 j.1 := rfl
              simp [e, ← h1, ew.symm_apply_apply]
            have hanc_iff : (∀ i : Fin 2, e.symm (u', r) (Fin.natAdd n i) = false) ↔
                (u' 1 = false ∧ u' 2 = false) := by
              constructor
              · intro h; exact ⟨hanc0.symm.trans (h 0), hanc1.symm.trans (h 1)⟩
              · intro h i; fin_cases i
                · exact hanc0.trans h.1
                · exact hanc1.trans h.2
            simp only [padZero, partialGrad, WithLp.ofLp_toLp, hanc_iff]
            have hw_prod : (∏ j : Fin n,
                if j.1 < m then resourceVec (Real.pi / 2 ^ (j : ℕ)) (e.symm (u', r) (Fin.castAdd 2 j))
                else if e.symm (u', r) (Fin.castAdd 2 j) = false then 1 else 0) =
                (if u' 0 = false then 1 else 0) * α r := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
              have hmw : ¬ w.1 < m := by simp [w]
              have hwterm : (if w.1 < m then resourceVec (Real.pi / 2 ^ (w : ℕ)) (e.symm (u', r) (Fin.castAdd 2 w))
                  else if e.symm (u', r) (Fin.castAdd 2 w) = false then 1 else 0) =
                  (if u' 0 = false then 1 else 0) := by
                rw [if_neg hmw, hdata_w]
              rw [hwterm]
              congr 1
              let er : Rest ≃ {j : Fin n // j ∈ Finset.univ.erase w} :=
                { toFun := fun a => ⟨a.1, Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩⟩
                  invFun := fun a => ⟨a.1, (Finset.mem_erase.mp a.2).1⟩
                  left_inv := fun ⟨_, _⟩ => rfl
                  right_inv := fun ⟨_, _⟩ => rfl }
              rw [← Finset.prod_attach (Finset.univ.erase w)]
              exact (Fintype.prod_equiv er
                (fun j : Rest =>
                  if j.1.1 < m then resourceVec (Real.pi / 2 ^ (j.1 : ℕ)) (r j) else
                    if r j = false then 1 else 0)
                (fun j : {j : Fin n // j ∈ Finset.univ.erase w} =>
                  if j.1.1 < m then resourceVec (Real.pi / 2 ^ (j.1 : ℕ)) (e.symm (u', r) (Fin.castAdd 2 j.1))
                  else if e.symm (u', r) (Fin.castAdd 2 j.1) = false then 1 else 0)
                (fun j => by dsimp [er]; simp only [hrest j])).symm
            rw [hw_prod]
            by_cases hu' : u' = (fun _ => false)
            · subst hu'; simp
            · rw [if_neg hu']
              have hex : u' 0 ≠ false ∨ u' 1 ≠ false ∨ u' 2 ≠ false := by
                by_contra hall
                push Not at hall
                apply hu'; funext i; fin_cases i
                · exact hall.1
                · exact hall.2.1
                · exact hall.2.2
              rcases hex with h0 | h1' | h2'
              · simp [h0]
              · simp [h1']
              · simp [h2']
          have halpha_sq : (∑ r : Rest → Bool, ‖α r‖ ^ 2) = 1 := by
            have hnorm1 : ‖padZero 2 (partialGrad m)‖ ^ 2 = 1 := by
              rw [norm_padZero, hnorm_pg m, one_pow]
            rw [← hnorm1, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e.symm,
              Fintype.sum_prod_type_right]
            apply Finset.sum_congr rfl
            intro r _
            simp_rw [hpg_m_fiber]
            rw [Finset.sum_eq_single (fun _ : Fin (1 + 2) => false)]
            · simp
            · intro u' _ hu'; simp [hu']
            · intro h; exact absurd (Finset.mem_univ _) h
          have hU_m_vec : ∀ u : Qubits (1 + 2),
              idealMap U_m 2 u (fun _ => false) =
                (if u 1 = false ∧ u 2 = false then 1 else 0) *
                  resourceVec (Real.pi / 2 ^ (w : ℕ)) (u 0) := by
            intro u
            simp only [idealMap, Matrix.of_apply]
            have h2_iff : (qubitsAppendEquiv 1 2 u).2 = (fun _ => false) ↔
                (u 1 = false ∧ u 2 = false) := by
              constructor
              · intro h
                exact ⟨by simpa [qubitsAppendEquiv] using congrFun h 0,
                  by simpa [qubitsAppendEquiv] using congrFun h 1⟩
              · intro h; funext j; fin_cases j
                · simpa [qubitsAppendEquiv] using h.1
                · simpa [qubitsAppendEquiv] using h.2
            by_cases h2' : (qubitsAppendEquiv 1 2 u).2 = (fun _ => false)
            · rw [if_pos h2', if_pos (h2_iff.mp h2'), one_mul]
              simp only [U_m, Gate.ofMatrix1, Matrix.submatrix_apply, qubitsAppendEquiv,
                Equiv.coe_fn_mk, Fin.castAdd_zero, Matrix.mul_apply, Fintype.sum_bool]
              unfold resourceVec rot plusVec
              simp only [Matrix.diagonal_apply, Matrix.mulVec_diagonal, hadamard, Matrix.of_apply]
              cases hu0 : u 0 <;> simp [w, hu0] <;> ring
            · rw [if_neg h2', if_neg (mt h2_iff.mpr h2'), zero_mul]
          have hemb_fiber : ∀ (u : Qubits (1 + 2)) (r : Rest → Bool),
              act (embedOp c_rot.unitary emb3) (padZero 2 (partialGrad m)) (e.symm (u, r)) -
                padZero 2 (partialGrad (m + 1)) (e.symm (u, r)) =
                (initializedMap c_rot.unitary - idealMap U_m 2) u (fun _ => false) * α r := by
            intro u r
            have hlhs : act (embedOp c_rot.unitary emb3) (padZero 2 (partialGrad m)) (e.symm (u, r)) =
                initializedMap c_rot.unitary u (fun _ => false) * α r := by
              simp only [act, embedOp, Matrix.mulVec, dotProduct, Matrix.of_apply, WithLp.ofLp_toLp]
              rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
              rw [Finset.sum_eq_single (fun _ : Fin (1 + 2) => false)]
              · rw [Finset.sum_eq_single r]
                · have hoff : ∀ a : Fin (n + 2), a ∉ Set.range emb3 →
                      e.symm (u, r) a = e.symm (fun _ => false, r) a := by
                    intro a ha
                    rcases ew.surjective a with ⟨inl_or_inr, rfl⟩
                    rcases inl_or_inr with i | j
                    · exact absurd ⟨i, rfl⟩ ha
                    · simp [e, ew.symm_apply_apply]
                  rw [if_pos hoff]
                  have hu1 : (e.symm (u, r)) ∘ emb3 = u := by
                    funext i
                    have hi : ew (Sum.inl i) = emb3 i := rfl
                    simp [e, ← hi, ew.symm_apply_apply]
                  have hu2 : (e.symm (fun _ : Fin (1 + 2) => false, r)) ∘ emb3 = (fun _ => false) := by
                    funext i
                    have hi : ew (Sum.inl i) = emb3 i := rfl
                    simp [e, ← hi, ew.symm_apply_apply]
                  have happend0 : Fin.append (fun _ : Fin 1 => false) (fun _ : Fin 2 => false) =
                      (fun _ : Fin (1 + 2) => false) := by
                    funext i; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) i
                  rw [hu1, hu2, hpg_m_fiber, if_pos rfl]
                  simp only [initializedMap, Matrix.of_apply, happend0]
                · intro r' _ hr'
                  have hnot : ¬ ∀ a : Fin (n + 2), a ∉ Set.range emb3 →
                      e.symm (u, r) a = e.symm (fun _ => false, r') a := by
                    intro h; apply hr'; funext j
                    have hj_not : Fin.castAdd 2 j.1 ∉ Set.range emb3 := by
                      rintro ⟨i, hi⟩
                      fin_cases i
                      · apply j.2; ext; have := congrArg Fin.val hi; simp [emb3] at this; exact this.symm
                      · have := congrArg Fin.val hi; simp [emb3] at this; omega
                      · have := congrArg Fin.val hi; simp [emb3] at this; omega
                    have hj_eq := h (Fin.castAdd 2 j.1) hj_not
                    have hrew : Fin.castAdd 2 j.1 = ew (Sum.inr j) := rfl
                    simpa [e, hrew, ew.symm_apply_apply] using hj_eq.symm
                  rw [if_neg hnot, zero_mul]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro u' _ hu'
                apply Finset.sum_eq_zero
                intro r' _
                rw [hpg_m_fiber, if_neg hu', mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hrhs : padZero 2 (partialGrad (m + 1)) (e.symm (u, r)) =
                idealMap U_m 2 u (fun _ => false) * α r := by
              have hdata_w : e.symm (u, r) (Fin.castAdd 2 w) = u 0 := by
                have h1 : ew (Sum.inl 0) = Fin.castAdd 2 w := rfl
                simp [e, ← h1, ew.symm_apply_apply]
              have hanc0 : e.symm (u, r) (Fin.natAdd n 0) = u 1 := by
                have h1 : ew (Sum.inl 1) = Fin.natAdd n 0 := rfl
                simp [e, ← h1, ew.symm_apply_apply]
              have hanc1 : e.symm (u, r) (Fin.natAdd n 1) = u 2 := by
                have h1 : ew (Sum.inl 2) = Fin.natAdd n 1 := rfl
                simp [e, ← h1, ew.symm_apply_apply]
              have hrest : ∀ j : Rest, e.symm (u, r) (Fin.castAdd 2 j.1) = r j := by
                intro j
                have h1 : ew (Sum.inr j) = Fin.castAdd 2 j.1 := rfl
                simp [e, ← h1, ew.symm_apply_apply]
              have hanc_iff : (∀ i : Fin 2, e.symm (u, r) (Fin.natAdd n i) = false) ↔
                  (u 1 = false ∧ u 2 = false) := by
                constructor
                · intro h; exact ⟨hanc0.symm.trans (h 0), hanc1.symm.trans (h 1)⟩
                · intro h i; fin_cases i
                  · exact hanc0.trans h.1
                  · exact hanc1.trans h.2
              simp only [padZero, partialGrad, WithLp.ofLp_toLp, hanc_iff, hU_m_vec u]
              have hw_prod : (∏ j : Fin n,
                  if j.1 < m + 1 then resourceVec (Real.pi / 2 ^ (j : ℕ)) (e.symm (u, r) (Fin.castAdd 2 j))
                  else if e.symm (u, r) (Fin.castAdd 2 j) = false then 1 else 0) =
                  resourceVec (Real.pi / 2 ^ (w : ℕ)) (u 0) * α r := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
                have hmw : w.1 < m + 1 := by simp [w]
                have hwterm : (if w.1 < m + 1 then resourceVec (Real.pi / 2 ^ (w : ℕ)) (e.symm (u, r) (Fin.castAdd 2 w))
                    else if e.symm (u, r) (Fin.castAdd 2 w) = false then 1 else 0) =
                    resourceVec (Real.pi / 2 ^ (w : ℕ)) (u 0) := by
                  rw [if_pos hmw, hdata_w]
                rw [hwterm]
                congr 1
                let er : Rest ≃ {j : Fin n // j ∈ Finset.univ.erase w} :=
                  { toFun := fun a => ⟨a.1, Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩⟩
                    invFun := fun a => ⟨a.1, (Finset.mem_erase.mp a.2).1⟩
                    left_inv := fun ⟨_, _⟩ => rfl
                    right_inv := fun ⟨_, _⟩ => rfl }
                rw [← Finset.prod_attach (Finset.univ.erase w)]
                exact (Fintype.prod_equiv er
                  (fun j : Rest =>
                    if j.1.1 < m then resourceVec (Real.pi / 2 ^ (j.1 : ℕ)) (r j) else
                      if r j = false then 1 else 0)
                  (fun j : {j : Fin n // j ∈ Finset.univ.erase w} =>
                    if j.1.1 < m + 1 then resourceVec (Real.pi / 2 ^ (j.1 : ℕ)) (e.symm (u, r) (Fin.castAdd 2 j.1))
                    else if e.symm (u, r) (Fin.castAdd 2 j.1) = false then 1 else 0)
                  (fun j => by
                    have hlt_iff : j.1.1 < m + 1 ↔ j.1.1 < m := by
                      constructor
                      · intro h; have : j.1.1 ≠ m := fun heq => j.2 (Fin.ext heq); omega
                      · intro h; omega
                    dsimp [er]
                    simp only [hrest j, hlt_iff])).symm
              rw [hw_prod]
              split_ifs <;> ring
            rw [hlhs, hrhs]
            simp [Matrix.sub_apply, sub_mul]
          have hsq : ‖act (embedOp c_rot.unitary emb3) (padZero 2 (partialGrad m)) -
              padZero 2 (partialGrad (m + 1))‖ ^ 2 ≤ δ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
            have hterm : ∀ r : Rest → Bool,
                ∑ u : Qubits (1 + 2),
                  ‖(act (embedOp c_rot.unitary emb3) (padZero 2 (partialGrad m)) -
                    padZero 2 (partialGrad (m + 1))) (e.symm (u, r))‖ ^ 2 =
                  ‖α r‖ ^ 2 * ∑ u : Qubits (1 + 2),
                    ‖(initializedMap c_rot.unitary - idealMap U_m 2) u (fun _ => false)‖ ^ 2 := by
              intro r
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro u _
              simp only [WithLp.ofLp_sub, Pi.sub_apply, hemb_fiber u r, norm_mul, mul_pow]
              ring
            simp_rw [hterm, ← Finset.sum_mul, halpha_sq, one_mul]
            have hcol := col_norm_le_frobNorm (initializedMap c_rot.unitary - idealMap U_m 2) (fun _ => false)
            have hsq_col : ∑ u : Qubits (1 + 2),
                ‖(initializedMap c_rot.unitary - idealMap U_m 2) u (fun _ => false)‖ ^ 2 =
                (Real.sqrt (∑ u : Qubits (1 + 2),
                  ‖(initializedMap c_rot.unitary - idealMap U_m 2) u (fun _ => false)‖ ^ 2)) ^ 2 :=
              (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
            rw [hsq_col]
            exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_trans hcol hrot_approx) 2
          exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (le_of_lt hδ_pos) hsq
        calc ‖act c_new.unitary (zeroKet (n + 2)) - padZero 2 (partialGrad (m + 1))‖
            ≤ ‖act c_new.unitary (zeroKet (n + 2)) -
                act (embedOp c_rot.unitary emb3) (padZero 2 (partialGrad m))‖ +
              ‖act (embedOp c_rot.unitary emb3) (padZero 2 (partialGrad m)) -
                padZero 2 (partialGrad (m + 1))‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ (m : ℝ) * δ + δ := add_le_add h1 h2
          _ = ((m + 1 : ℕ) : ℝ) * δ := by push_cast; ring
  rcases hstep n le_rfl with ⟨c, hsize, herr⟩
  have hpg_n : partialGrad n = gradState n := by
    ext x
    simp only [partialGrad, gradState, WithLp.ofLp_toLp]
    apply Finset.prod_congr rfl
    intro j _
    simp [j.2]
  rw [hpg_n] at herr
  rw [hinvδ] at hsize
  refine ⟨c, hsize, le_trans herr (le_of_eq ?_)⟩
  calc (n : ℝ) * δ = (n : ℝ) * (((1 / 2 : ℝ) ^ n) / (n : ℝ)) := rfl
    _ = ((1 : ℝ) / 2) ^ n := mul_div_cancel₀ _ (ne_of_gt hn_pos)

lemma arcsin_lip {x y : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 3 / 4) (hy0 : 0 ≤ y) (hy : y ≤ 3 / 4) :
    |Real.arcsin x - Real.arcsin y| ≤ 2 * |x - y| := by
  have haux : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 3 / 4 → Real.arcsin b - Real.arcsin a ≤ 2 * (b - a) := by
    intro a b ha hab hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hcont : ContinuousOn Real.arcsin (Set.Icc a b) := Real.continuous_arcsin.continuousOn
      have hdiff : ∀ t ∈ Set.Ioo a b, HasDerivAt Real.arcsin (1 / Real.sqrt (1 - t ^ 2)) t := by
        intro t ht
        exact Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2])
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope Real.arcsin (fun t => 1 / Real.sqrt (1 - t ^ 2))
        hlt hcont hdiff
      have hderiv_le : 1 / Real.sqrt (1 - c ^ 2) ≤ 2 := by
        have hc2 : 1 / 4 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
        have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt (1 - c ^ 2) := by
          rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
          exact Real.sqrt_le_sqrt hc2
        rw [div_le_iff₀ (by linarith)]
        linarith
      rw [eq_div_iff (by linarith)] at hmv
      nlinarith
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.arcsin_le_arcsin hxy)),
      abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, neg_sub]
    exact haux x y hx0 hxy hy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.arcsin_le_arcsin hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact haux y x hy0 hyx hx

lemma dampMat_mem_unitaryGroup (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let s := Real.sqrt (1 - q ^ 2)
    (Matrix.of fun a b : Bool =>
      if a = false ∧ b = false then (q : ℂ)
      else if a = false ∧ b = true then -(s : ℂ)
      else if a = true ∧ b = false then (s : ℂ)
      else (q : ℂ)).submatrix (fun b : Qubits 1 => b 0) (fun b => b 0) ∈
      Matrix.unitaryGroup (Qubits 1) ℂ := by
  intro s
  rw [Matrix.mem_unitaryGroup_iff]
  ext y z
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply]
  let e : Qubits 1 ≃ Bool :=
    { toFun := fun x => x 0, invFun := fun b _ => b,
      left_inv := fun x => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
  have hsum : ∑ j : Qubits 1,
      (if y 0 = false ∧ j 0 = false then (q : ℂ) else if y 0 = false ∧ j 0 = true then -(s : ℂ)
        else if y 0 = true ∧ j 0 = false then (s : ℂ) else (q : ℂ)) *
      star (if z 0 = false ∧ j 0 = false then (q : ℂ) else if z 0 = false ∧ j 0 = true then -(s : ℂ)
        else if z 0 = true ∧ j 0 = false then (s : ℂ) else (q : ℂ)) =
      ∑ b : Bool,
      (if y 0 = false ∧ b = false then (q : ℂ) else if y 0 = false ∧ b = true then -(s : ℂ)
        else if y 0 = true ∧ b = false then (s : ℂ) else (q : ℂ)) *
      star (if z 0 = false ∧ b = false then (q : ℂ) else if z 0 = false ∧ b = true then -(s : ℂ)
        else if z 0 = true ∧ b = false then (s : ℂ) else (q : ℂ)) :=
    Equiv.sum_comp e (fun b =>
      (if y 0 = false ∧ b = false then (q : ℂ) else if y 0 = false ∧ b = true then -(s : ℂ)
        else if y 0 = true ∧ b = false then (s : ℂ) else (q : ℂ)) *
      star (if z 0 = false ∧ b = false then (q : ℂ) else if z 0 = false ∧ b = true then -(s : ℂ)
        else if z 0 = true ∧ b = false then (s : ℂ) else (q : ℂ)))
  rw [hsum, Fintype.sum_bool]
  have hs2 : s ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs2C : (s : ℂ) ^ 2 + (q : ℂ) ^ 2 = 1 := by exact_mod_cast (by linarith : s ^ 2 + q ^ 2 = 1)
  by_cases hyz : y = z
  · subst hyz
    rw [if_pos rfl]
    cases y 0 <;> simp <;> linear_combination hs2C
  · rw [if_neg hyz]
    have h0 : y 0 ≠ z 0 := fun h => hyz (funext fun i => by fin_cases i; exact h)
    cases hy : y 0 <;> cases hz : z 0 <;> simp_all <;> ring

lemma norm_projZero_le {n a : ℕ} (ψ : EuclideanSpace ℂ (Qubits (n + a))) :
    ‖projZero ψ‖ ≤ ‖ψ‖ := by
  have hsq : ‖projZero ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let f : Qubits n ↪ Qubits (n + a) :=
      ⟨fun x => Fin.append x (fun _ => false), fun x₁ x₂ h => by
        funext i; have := congrFun h (Fin.castAdd a i); simpa [Fin.append_left] using this⟩
    calc ∑ x : Qubits n, ‖projZero ψ x‖ ^ 2
        = ∑ x : Qubits n, ‖ψ (f x)‖ ^ 2 := rfl
      _ = ∑ z ∈ Finset.univ.image f, ‖ψ z‖ ^ 2 :=
        (Finset.sum_image (f := fun z => ‖ψ z‖ ^ 2) (g := f) (fun _ _ _ _ h => f.injective h)).symm
      _ ≤ ∑ z : Qubits (n + a), ‖ψ z‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  nlinarith [norm_nonneg (projZero ψ), norm_nonneg ψ]

lemma norm_dir_diff {ι : Type*} [Fintype ι] (g u : EuclideanSpace ℂ ι) (γ : ℂ)
    (hg : 0 < ‖g‖) (hγ : 0 < ‖γ‖) (hu : ‖u‖ = 1) :
    ‖((‖g‖⁻¹ : ℝ) : ℂ) • g - (γ / (‖γ‖ : ℂ)) • u‖ ≤ 2 * ‖g - γ • u‖ / ‖γ‖ := by
  have h1 : ((‖g‖⁻¹ : ℝ) : ℂ) • g - (γ / (‖γ‖ : ℂ)) • u =
      ((‖γ‖⁻¹ : ℝ) : ℂ) • (g - γ • u) + (((‖g‖⁻¹ - ‖γ‖⁻¹ : ℝ) : ℂ)) • g := by
    ext i
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_inv]
    ring
  rw [h1]
  have hnorm1 : ‖((‖γ‖⁻¹ : ℝ) : ℂ) • (g - γ • u)‖ = ‖g - γ • u‖ / ‖γ‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  have hnorm2 : ‖(((‖g‖⁻¹ - ‖γ‖⁻¹ : ℝ) : ℂ)) • g‖ ≤ ‖g - γ • u‖ / ‖γ‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have habs : |‖g‖⁻¹ - ‖γ‖⁻¹| * ‖g‖ = |‖γ‖ - ‖g‖| / ‖γ‖ := by
      rw [show ‖g‖⁻¹ - ‖γ‖⁻¹ = (‖γ‖ - ‖g‖) / (‖g‖ * ‖γ‖) by field_simp]
      rw [abs_div, abs_of_pos (mul_pos hg hγ)]
      field_simp
    rw [habs]
    have htri : |‖γ‖ - ‖g‖| ≤ ‖g - γ • u‖ := by
      have hγu : ‖γ • u‖ = ‖γ‖ := by rw [norm_smul, hu, mul_one]
      rw [← hγu, abs_sub_comm]
      exact abs_norm_sub_norm_le g (γ • u)
    exact div_le_div_of_nonneg_right htri (le_of_lt hγ)
  calc ‖((‖γ‖⁻¹ : ℝ) : ℂ) • (g - γ • u) + (((‖g‖⁻¹ - ‖γ‖⁻¹ : ℝ) : ℂ)) • g‖
      ≤ ‖((‖γ‖⁻¹ : ℝ) : ℂ) • (g - γ • u)‖ + ‖(((‖g‖⁻¹ - ‖γ‖⁻¹ : ℝ) : ℂ)) • g‖ := norm_add_le _ _
    _ ≤ ‖g - γ • u‖ / ‖γ‖ + ‖g - γ • u‖ / ‖γ‖ := add_le_add (le_of_eq hnorm1) hnorm2
    _ = 2 * ‖g - γ • u‖ / ‖γ‖ := by ring

lemma unit_complex_eq_exp (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ φ : ℝ, z = Complex.exp ((φ : ℂ) * Complex.I) := by
  refine ⟨z.arg, ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  exact h.symm

end Theorem3Proof

set_option maxHeartbeats 1600000 in
theorem solution :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∃ (a : ℕ) (U : Circuit CliffordT (n + a)) (φ : ℝ),
        (U.size : ℝ) ≤ C * n ∧
        ‖act U.unitary (zeroKet (n + a)) -
            Complex.exp ((φ : ℂ) * Complex.I) • padZero a (gradState n)‖ ≤ ((1 : ℝ) / 2) ^ n := by
  rcases CliffordTApprox.Ancilla.main_result with ⟨A_kmm, hA_pos, hKMM_raw⟩
  have hKMM : ∀ U : Matrix (Qubits 1) (Qubits 1) ℂ,
      U ∈ Matrix.unitaryGroup (Qubits 1) ℂ →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ c : Circuit CliffordT (1 + 2),
        frobNorm (initializedMap c.unitary - idealMap U 2) ≤ ε ∧
        (c.size : ℝ) ≤ A_kmm * (Real.log (1 / ε) / Real.log 2 + 1) := hKMM_raw
  rcases ConstOverheadCompile.Main.Supplement.theorem_10 with ⟨c₀, hT10_all⟩
  rcases hT10_all c₀ le_rfl with ⟨C₁_raw, hT10⟩
  let C₁ : ℝ := max C₁_raw 1
  have hC₁_ge : 1 ≤ C₁ := le_max_right _ _
  have hC₁_raw : C₁_raw ≤ C₁ := le_max_left _ _
  let C_small : ℝ := A_kmm * (max 0 (Real.log ((12 : ℝ) * (2 : ℝ) ^ 12) / Real.log 2) + 1)
  let C_large : ℝ := 2000 * (C₁ + 3 * A_kmm + 1000 * (C₁ + 4))
  refine ⟨max C_small C_large, fun n hn => ?_⟩
  by_cases hsmall : n < 12
  · rcases Theorem3Proof.prepare_gradState_direct_kmm A_kmm hA_pos hKMM n hn with ⟨c, hsize, herr⟩
    refine ⟨2, c, 0, ?_, ?_⟩
    · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hn12 : (n : ℝ) * (2 : ℝ) ^ n ≤ (12 : ℝ) * (2 : ℝ) ^ 12 := by
        have h1 : (n : ℝ) ≤ 12 := by exact_mod_cast (le_of_lt hsmall)
        have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ 12 :=
          pow_le_pow_right₀ (by norm_num) (le_of_lt hsmall)
        exact mul_le_mul h1 h2 (by positivity) (by norm_num)
      have hlog_le : Real.log ((n : ℝ) * (2 : ℝ) ^ n) / Real.log 2 ≤
          max 0 (Real.log ((12 : ℝ) * (2 : ℝ) ^ 12) / Real.log 2) := by
        apply le_trans _ (le_max_right _ _)
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (by positivity) hn12) (le_of_lt hlog2_pos)
      have hle_small : (c.size : ℝ) ≤ C_small * (n : ℝ) := by
        calc (c.size : ℝ)
            ≤ (n : ℝ) * (A_kmm * (Real.log ((n : ℝ) * (2 : ℝ) ^ n) / Real.log 2 + 1)) := hsize
          _ ≤ (n : ℝ) * C_small := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              dsimp [C_small]
              exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hA_pos)
          _ = C_small * (n : ℝ) := mul_comm _ _
      exact le_trans hle_small (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
      exact herr
  · push Not at hsmall
    rcases hT10 n hn with ⟨a, W, ha_le, hW_size, hγ_ge, hW_err⟩
    have ha_le' : (a : ℝ) ≤ C₁ * n := le_trans ha_le (mul_le_mul_of_nonneg_right hC₁_raw (by positivity))
    have hW_size' : (W.size : ℝ) ≤ C₁ * n := le_trans hW_size (mul_le_mul_of_nonneg_right hC₁_raw (by positivity))
    let ψ_W := act W.unitary (zeroKet (n + a))
    let g_W := projZero ψ_W
    let p := ‖g_W‖
    have h2n_le : ((1 : ℝ) / 2) ^ (2 * n) ≤ (1 / 2 : ℝ) ^ 24 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2n_small : ((1 : ℝ) / 2) ^ (2 * n) ≤ 0.001 := by
      calc ((1 : ℝ) / 2) ^ (2 * n) ≤ (1 / 2 : ℝ) ^ 24 := h2n_le
        _ ≤ 0.001 := by norm_num
    have hp_ge : (0.005 : ℝ) ≤ p := by
      have h1 : ‖gammaC c₀ n‖ - ‖g_W‖ ≤ ‖g_W - gammaC c₀ n • gradExp n‖ := by
        have hγn : ‖gammaC c₀ n • gradExp n‖ = ‖gammaC c₀ n‖ := by
          rw [norm_smul, Theorem3Proof.norm_gradExp, mul_one]
        rw [← hγn]
        exact le_trans (le_abs_self _) (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le g_W _)
      linarith
    have hp_le : p ≤ 1 := by
      have h1 : ‖g_W‖ ≤ ‖ψ_W‖ := Theorem3Proof.norm_projZero_le ψ_W
      have h2 : ‖ψ_W‖ = 1 := by
        rw [act_norm_of_mem_unitaryGroup (Theorem3Proof.circuit_unitary_mem_unitaryGroup W)]
        simp [zeroKet, ket]
      linarith
    have harcsin_ge : (0.005 : ℝ) ≤ Real.arcsin p := by
      have hsin_le : Real.sin (Real.arcsin p) ≤ Real.arcsin p := by
        have h0 : 0 ≤ Real.arcsin p := Real.arcsin_nonneg.mpr (by linarith)
        exact Real.sin_le h0
      rw [Real.sin_arcsin (by linarith) hp_le] at hsin_le
      linarith
    let r : ℕ := max 1 ⌈Real.pi / (4 * Real.arcsin p) - 1 / 2⌉₊
    have hr_ge1 : 1 ≤ r := le_max_left _ _
    have hr_le200 : r ≤ 200 := by
      apply max_le (by norm_num)
      rw [Nat.ceil_le]
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have hdiv : Real.pi / (4 * Real.arcsin p) ≤ 200 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    let α_t : ℝ := Real.pi / (2 * (2 * (r : ℝ) + 1))
    have hα_pos : 0 < α_t := by dsimp [α_t]; positivity
    have hα_le_pi6 : α_t ≤ Real.pi / 6 := by
      dsimp [α_t]
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [Real.pi_pos]
    have hα_le_arcsin : α_t ≤ Real.arcsin p := by
      have hceil : Real.pi / (4 * Real.arcsin p) - 1 / 2 ≤ (r : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
      dsimp [α_t]
      rw [div_le_iff₀ (by positivity)]
      have h1 : Real.pi / (4 * Real.arcsin p) ≤ (r : ℝ) + 1 / 2 := by linarith
      rw [div_le_iff₀ (by linarith)] at h1
      linarith
    let s_t : ℝ := Real.sin α_t
    have hs_pos : 0 < s_t := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
    have hs_le_half : s_t ≤ 1 / 2 := by
      have hmono : Real.sin α_t ≤ Real.sin (Real.pi / 6) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hα_le_pi6
      rwa [Real.sin_pi_div_six] at hmono
    have hs_le_p : s_t ≤ p := by
      have hmono : Real.sin α_t ≤ Real.sin (Real.arcsin p) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (Real.arcsin_le_pi_div_two p) hα_le_arcsin
      rwa [Real.sin_arcsin (by linarith) hp_le] at hmono
    let q : ℝ := s_t / p
    have hq_pos : 0 < q := div_pos hs_pos (by linarith)
    have hq_le1 : q ≤ 1 := (div_le_one (by linarith)).mpr hs_le_p
    -- Synthesize damping 1-qubit unitary V_mat via CliffordTApprox.Ancilla.main_result (2 clean ancillas)
    let δ : ℝ := ((1 : ℝ) / 2) ^ (2 * n)
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hδ_le1 : δ ≤ 1 := by dsimp [δ]; exact pow_le_one₀ (by norm_num) (by norm_num)
    have hδ_le : δ ≤ ((1 : ℝ) / 2) ^ (2 * n) := le_rfl
    let V_mat : Matrix (Qubits 1) (Qubits 1) ℂ :=
      (Matrix.of fun a b : Bool =>
        if a = false ∧ b = false then (q : ℂ)
        else if a = false ∧ b = true then -(Real.sqrt (1 - q ^ 2) : ℂ)
        else if a = true ∧ b = false then (Real.sqrt (1 - q ^ 2) : ℂ)
        else (q : ℂ)).submatrix (fun b : Qubits 1 => b 0) (fun b => b 0)
    rcases hKMM V_mat (Theorem3Proof.dampMat_mem_unitaryGroup q (le_of_lt hq_pos) hq_le1)
      δ hδ_pos hδ_le1 with ⟨c_V, hcV_approx, hcV_size⟩
    have hcV_size_le : (c_V.size : ℝ) ≤ (3 * A_kmm) * (n : ℝ) := by
      have hinv : 1 / δ = (2 : ℝ) ^ (2 * n) := by
        dsimp [δ]; rw [one_div, one_div, inv_pow, inv_inv]
      have hlog_eq : Real.log (1 / δ) / Real.log 2 = 2 * (n : ℝ) := by
        rw [hinv, Real.log_pow]
        have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
        push_cast
        field_simp [hlog2_ne]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      calc (c_V.size : ℝ)
          ≤ A_kmm * (Real.log (1 / δ) / Real.log 2 + 1) := hcV_size
        _ = A_kmm * (2 * (n : ℝ) + 1) := by rw [hlog_eq]
        _ ≤ A_kmm * (3 * (n : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hA_pos)
            linarith
        _ = (3 * A_kmm) * (n : ℝ) := by ring
    -- Build the amplitude amplification circuit on k + s wires where k = s = n + a + 3
    let k : ℕ := n + a + 3
    let s : ℕ := n + a + 3
    let W_k : Circuit CliffordT k :=
      Theorem3Proof.embedCircuit W (Fin.castAddEmb 3) ++
      Theorem3Proof.embedCircuit c_V (Fin.natAddEmb (n + a))
    let W_full : Circuit CliffordT (k + s) :=
      Theorem3Proof.embedCircuit W_k (Fin.castAddEmb s)
    let targets_good : Fin (a + 3) ↪ Fin k :=
      ⟨fun i => ⟨n + i.1, by omega⟩, fun i j h => Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)⟩
    let scratch_good : Fin (a + 3) ↪ Fin s :=
      ⟨fun i => ⟨i.1, by omega⟩, fun i j h => Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hdisj_good : ∀ i j : Fin (a + 3),
        (targets_good.trans (Fin.castAddEmb s)) i ≠ (scratch_good.trans (Fin.natAddEmb k)) j := by
      intro i j h; have := congrArg Fin.val h; simp [targets_good, scratch_good] at this; omega
    let R_good_circ : Circuit CliffordT (k + s) :=
      Theorem3Proof.reflZeroCircuit (by omega : 1 ≤ a + 3)
        (targets_good.trans (Fin.castAddEmb s)) (scratch_good.trans (Fin.natAddEmb k)) hdisj_good
    let targets_0 : Fin k ↪ Fin k := Function.Embedding.refl (Fin k)
    let scratch_0 : Fin k ↪ Fin s := Function.Embedding.refl (Fin k)
    have hdisj_0 : ∀ i j : Fin k,
        (targets_0.trans (Fin.castAddEmb s)) i ≠ (scratch_0.trans (Fin.natAddEmb k)) j := by
      intro i j h; have := congrArg Fin.val h; simp [targets_0, scratch_0] at this; omega
    let R_0_circ : Circuit CliffordT (k + s) :=
      Theorem3Proof.reflZeroCircuit (by omega : 1 ≤ k)
        (targets_0.trans (Fin.castAddEmb s)) (scratch_0.trans (Fin.natAddEmb k)) hdisj_0
    let Q_circ : Circuit CliffordT (k + s) :=
      R_good_circ ++ Theorem3Proof.adjointCircuit W_full ++ R_0_circ ++ W_full
    let U_ks : Circuit CliffordT (k + s) := W_full ++ (List.replicate r Q_circ).flatten
    -- Cast wires from k + s = (n + a + 3) + (n + a + 3) to n + (a + 3 + (n + a + 3))
    let a' : ℕ := a + 3 + s
    have hdim : k + s = n + a' := by omega
    let castEmb : Fin (k + s) ↪ Fin (n + a') := (Fin.castOrderIso hdim).toEmbedding
    let U_final : Circuit CliffordT (n + a') := Theorem3Proof.embedCircuit U_ks castEmb
    -- Compute size bound
    have hU_size : (U_final.size : ℝ) ≤ C_large * (n : ℝ) := by
      have hs_eq : U_final.size = U_ks.size := Theorem3Proof.embedCircuit_size U_ks castEmb
      have hWk_size : (W_k.size : ℝ) ≤ (C₁ + 3 * A_kmm) * (n : ℝ) := by
        have h1 : W_k.size = W.size + c_V.size := by
          simp [W_k, Theorem3Proof.circuit_size_append, Theorem3Proof.embedCircuit_size]
        rw [h1]; push_cast; nlinarith
      have hWf_size : (W_full.size : ℝ) ≤ (C₁ + 3 * A_kmm) * (n : ℝ) := by
        rw [Theorem3Proof.embedCircuit_size]; exact hWk_size
      have hRg_size : (R_good_circ.size : ℝ) ≤ 310 * ((a : ℝ) + 3) + 4 := by
        have := Theorem3Proof.reflZeroCircuit_size (by omega : 1 ≤ a + 3)
          (targets_good.trans (Fin.castAddEmb s)) (scratch_good.trans (Fin.natAddEmb k)) hdisj_good
        exact_mod_cast this
      have hR0_size : (R_0_circ.size : ℝ) ≤ 310 * ((n : ℝ) + (a : ℝ) + 3) + 4 := by
        have := Theorem3Proof.reflZeroCircuit_size (by omega : 1 ≤ k)
          (targets_0.trans (Fin.castAddEmb s)) (scratch_0.trans (Fin.natAddEmb k)) hdisj_0
        exact_mod_cast this
      have hQ_size : (Q_circ.size : ℝ) ≤ 8 * (C₁ + 3 * A_kmm) * (n : ℝ) + 1000 * (C₁ + 4) * (n : ℝ) := by
        have h1 : Q_circ.size = R_good_circ.size + (Theorem3Proof.adjointCircuit W_full).size +
            R_0_circ.size + W_full.size := by
          simp [Q_circ, Theorem3Proof.circuit_size_append]; omega
        have hadj : ((Theorem3Proof.adjointCircuit W_full).size : ℝ) ≤ 7 * (W_full.size : ℝ) := by
          exact_mod_cast Theorem3Proof.adjointCircuit_size W_full
        rw [h1]; push_cast
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      have hrep_size : ((Circuit.size (List.replicate r Q_circ).flatten : ℕ) : ℝ) = (r : ℝ) * (Q_circ.size : ℝ) := by
        simp [Circuit.size]
      have hUks_size : (U_ks.size : ℝ) = (W_full.size : ℝ) + (r : ℝ) * (Q_circ.size : ℝ) := by
        rw [Theorem3Proof.circuit_size_append]; push_cast; rw [hrep_size]
      rw [hs_eq, hUks_size]
      have hr_le : (r : ℝ) ≤ 200 := by exact_mod_cast hr_le200
      have hQ_nonneg : (0 : ℝ) ≤ (Q_circ.size : ℝ) := by positivity
      dsimp [C_large]
      nlinarith
    -- Now analyze the action of U_ks on zeroKet (k + s) via ampAmp_iterate on Qubits k
    let P_good : Matrix (Qubits k) (Qubits k) ℂ :=
      Matrix.diagonal fun x => if ∀ i : Fin (a + 3), x (targets_good i) = false then 1 else 0
    let P_0 : Matrix (Qubits k) (Qubits k) ℂ :=
      Matrix.diagonal fun x => if ∀ i : Fin k, x (targets_0 i) = false then 1 else 0
    have hP0_eq : P_0 = Matrix.vecMulVec (zeroKet k) (star (zeroKet k)) := by
      ext x y
      simp only [P_0, targets_0, Function.Embedding.refl_apply, Matrix.diagonal_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, zeroKet, ket, PiLp.single_apply]
      by_cases hx : x = (fun _ => false)
      · subst hx
        by_cases hy : y = (fun _ => false)
        · subst hy; simp
        · simp [hy, Ne.symm hy]
      · have hnot : ¬ ∀ i : Fin k, x i = false := fun h => hx (funext h)
        simp [hx, hnot]
    let Q_k : Matrix (Qubits k) (Qubits k) ℂ :=
      W_k.unitary * (1 - (2 : ℂ) • P_0) * star W_k.unitary * (1 - (2 : ℂ) • P_good)
    have hQ_pad : ∀ ψ : EuclideanSpace ℂ (Qubits k),
        act Q_circ.unitary (padZero s ψ) = padZero s (act Q_k ψ) := by
      intro ψ
      simp only [Q_circ, Theorem3Proof.circuit_unitary_append, Theorem3Proof.act_mul]
      rw [Theorem3Proof.act_reflZeroCircuit_padZero,
        Theorem3Proof.adjointCircuit_unitary, Theorem3Proof.embedCircuit_unitary,
        Theorem3Proof.embedOp_star, Theorem3Proof.act_padZero_embedOp,
        Theorem3Proof.act_reflZeroCircuit_padZero,
        Theorem3Proof.act_padZero_embedOp]
      simp only [Q_k, Theorem3Proof.act_mul]
      rfl
    have hUks_act : act U_ks.unitary (zeroKet (k + s)) =
        padZero s (act (Q_k ^ r) (act W_k.unitary (zeroKet k))) := by
      rw [← Theorem3Proof.padZero_zeroKet k s]
      simp only [U_ks, Theorem3Proof.circuit_unitary_append, Theorem3Proof.act_mul]
      rw [Theorem3Proof.embedCircuit_unitary, Theorem3Proof.act_padZero_embedOp]
      have hrep : ∀ m : ℕ, ∀ ψ : EuclideanSpace ℂ (Qubits k),
          act (Circuit.unitary (List.replicate m Q_circ).flatten) (padZero s ψ) =
            padZero s (act (Q_k ^ m) ψ) := by
        intro m
        induction m with
        | zero => intro ψ; simp only [List.replicate_zero, List.flatten_nil, Circuit.unitary,
            List.map_nil, List.reverse_nil, List.prod_nil, pow_zero, Theorem3Proof.act_one]
        | succ t ih =>
          intro ψ
          rw [List.replicate_succ, List.flatten_cons, Theorem3Proof.circuit_unitary_append,
            Theorem3Proof.act_mul, hQ_pad, ih, ← Theorem3Proof.act_mul, ← pow_succ]
      exact hrep r (act W_k.unitary (zeroKet k))
    -- Compute act P_good (act W_k.unitary (zeroKet k)) = c00 • padZero (a + 3) g_W
    let c00 : ℂ := c_V.unitary (fun _ => false) (fun _ => false)
    have hPg_act : act P_good (act W_k.unitary (zeroKet k)) =
        c00 • padZero (a + 3) g_W := by
      have hWk_zero : act W_k.unitary (zeroKet k) =
          act (embedOp c_V.unitary (Fin.natAddEmb (n + a))) (padZero 3 ψ_W) := by
        simp only [W_k, Theorem3Proof.circuit_unitary_append, Theorem3Proof.act_mul,
          Theorem3Proof.embedCircuit_unitary]
        rw [← Theorem3Proof.padZero_zeroKet (n + a) 3, Theorem3Proof.act_padZero_embedOp]
      ext z
      rw [hWk_zero]
      simp only [P_good, act, Matrix.mulVec_diagonal, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, padZero, WithLp.ofLp_toLp]
      by_cases hall : ∀ i : Fin (a + 3), z (targets_good i) = false
      · have hall' : ∀ i : Fin (a + 3), z (Fin.natAdd n i) = false := fun i => by
          have := hall i; convert this using 2; exact Fin.ext rfl
        have hz_last : ∀ i : Fin (1 + 2), z (Fin.natAdd (n + a) i) = false := fun i => by
          have := hall ⟨a + i.1, by omega⟩
          convert this using 2
          exact Fin.ext (by change (n + a) + i.1 = n + (a + i.1); omega)
        rw [if_pos hall, one_mul, if_pos hall', mul_one]
        simp only [embedOp, Matrix.mulVec, dotProduct, Matrix.of_apply]
        rw [Finset.sum_eq_single z]
        · have h1 : z ∘ ⇑(Fin.natAddEmb (n + a)) = (fun _ => false) := funext hz_last
          rw [if_pos (fun _ _ => rfl), h1]
          have hpad_z : padZero 3 ψ_W z = g_W (fun i : Fin n => z (Fin.castAdd (a + 3) i)) := by
            simp only [padZero, g_W, projZero, WithLp.ofLp_toLp]
            have hlast3 : ∀ i : Fin 3, z (Fin.natAdd (n + a) i) = false := hz_last
            rw [if_pos hlast3, mul_one]
            exact congrArg (WithLp.ofLp ψ_W) (funext fun j => by
              refine Fin.addCases (fun i => ?_) (fun i => ?_) j
              · simp only [Fin.append_left]; exact congrArg z (Fin.ext rfl)
              · simp only [Fin.append_right]
                convert hall (Fin.castAdd 3 i) using 2; exact Fin.ext rfl)
          change c00 * padZero 3 ψ_W z = c00 * g_W (fun i : Fin n => z (Fin.castAdd (a + 3) i))
          rw [hpad_z]
        · intro y _ hyz
          by_cases hlast_y : ∀ i : Fin 3, y (Fin.natAdd (n + a) i) = false
          · have hnot : ¬ ∀ w : Fin k, w ∉ Set.range (Fin.natAddEmb (n + a)) → z w = y w := by
              intro hoff; apply hyz; funext w
              by_cases hw : n + a ≤ w.1
              · let j : Fin (1 + 2) := ⟨w.1 - (n + a), by omega⟩
                have hw_eq : w = Fin.natAdd (n + a) j := Fin.ext (by simp [j]; omega)
                rw [hw_eq, hz_last j, hlast_y j]
              · have hnot_mem : w ∉ Set.range (Fin.natAddEmb (n + a)) := by
                  rintro ⟨i, hi⟩
                  have := congrArg Fin.val hi
                  simp at this
                  omega
                exact (hoff w hnot_mem).symm
            rw [if_neg hnot, zero_mul]
          · rw [if_neg hlast_y, mul_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hall' : ¬ ∀ i : Fin (a + 3), z (Fin.natAdd n i) = false := fun h =>
          hall fun i => by convert h i using 2; exact Fin.ext rfl
        rw [if_neg hall, if_neg hall']; simp
    -- Bound |‖c00‖ - q| ≤ δ via entry_norm_le_frobNorm
    have hc00_diff : |‖c00‖ - q| ≤ δ := by
      have hsub_entry : (initializedMap c_V.unitary - idealMap V_mat 2) (fun _ => false) (fun _ => false) =
          c00 - (q : ℂ) := by
        simp only [Matrix.sub_apply, initializedMap, idealMap, Matrix.of_apply, c00]
        have happ : Fin.append (fun _ : Fin 1 => false) (fun _ : Fin 2 => false) =
            (fun _ : Fin (1 + 2) => false) := by
          funext i; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) i
        have hqeq : (qubitsAppendEquiv 1 2 (fun _ => false)).2 = (fun _ => false) := by
          funext i; rfl
        have hq0 : (qubitsAppendEquiv 1 2 (fun _ => false)).1 0 = false := rfl
        rw [happ, hqeq, if_pos rfl]
        simp [V_mat, hq0]
      have hnorm_sub : ‖c00 - (q : ℂ)‖ ≤ δ := by
        rw [← hsub_entry]
        exact le_trans (Theorem3Proof.entry_norm_le_frobNorm _ _ _) hcV_approx
      have htri : |‖c00‖ - q| ≤ ‖c00 - (q : ℂ)‖ := by
        have hnorm_q : ‖(q : ℂ)‖ = q := by
          rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hq_pos)]
        calc |‖c00‖ - q| = |‖c00‖ - ‖(q : ℂ)‖| := by rw [hnorm_q]
          _ ≤ ‖c00 - (q : ℂ)‖ := abs_norm_sub_norm_le c00 (q : ℂ)
      exact le_trans htri hnorm_sub
    let p' : ℝ := ‖act P_good (act W_k.unitary (zeroKet k))‖
    have hp'_eq : p' = ‖c00‖ * p := by
      dsimp [p']
      rw [hPg_act, norm_smul, Theorem3Proof.norm_padZero]
    have hp'_diff : |p' - s_t| ≤ δ := by
      rw [hp'_eq, show s_t = q * p by dsimp [q]; field_simp [show p ≠ 0 by linarith]]
      rw [← sub_mul, abs_mul, abs_of_pos (by linarith : 0 < p)]
      calc |‖c00‖ - q| * p ≤ δ * 1 := mul_le_mul hc00_diff hp_le (by linarith) (le_of_lt hδ_pos)
        _ = δ := mul_one δ
    have hs_ge : (0.002 : ℝ) ≤ s_t := by
      have hα_ge : (0.003 : ℝ) ≤ α_t := by
        dsimp [α_t]
        have hr_le : (r : ℝ) ≤ 200 := by exact_mod_cast hr_le200
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hsin_ge : α_t - α_t ^ 3 / 6 ≤ Real.sin α_t := by
        have := Real.sin_gt_sub_cube hα_pos
        linarith
      have hα_le1 : α_t ≤ 1 := by linarith [Real.pi_lt_four]
      have hα_sq : α_t ^ 2 ≤ 1 := by nlinarith
      have hcube : α_t ^ 3 / 6 ≤ α_t / 6 := by
        have h3 : α_t ^ 3 ≤ α_t := by nlinarith
        linarith
      dsimp [s_t]; linarith
    have hp'_pos : 0 < p' := by
      have := (abs_sub_le_iff.mp hp'_diff).2
      linarith
    have hp'_le34 : p' ≤ 3 / 4 := by
      have := (abs_sub_le_iff.mp hp'_diff).1
      linarith
    have hp'_lt1 : p' < 1 := by linarith
    have hc00_pos : 0 < ‖c00‖ := by
      by_contra h; push Not at h
      have h0 : ‖c00‖ = 0 := le_antisymm h (norm_nonneg _)
      rw [h0, zero_mul] at hp'_eq; linarith
    -- Apply ampAmp_iterate
    have hP_idem : P_good * P_good = P_good := by
      dsimp [P_good]
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext x; split_ifs <;> simp
    have hP_herm : star P_good = P_good := by
      ext x y
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, P_good, Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy; split_ifs <;> simp
      · rw [if_neg hxy, if_neg (Ne.symm hxy), star_zero]
    have hzk_norm : ‖zeroKet k‖ = 1 := by simp [zeroKet, ket]
    have hAA := Theorem3Proof.ampAmp_iterate W_k.unitary P_good (zeroKet k)
      (Theorem3Proof.circuit_unitary_mem_unitaryGroup W_k) hP_idem hP_herm hzk_norm
      hp'_pos hp'_lt1 r
    -- Rewrite Q_k to match ampAmp_iterate's Q
    have hQk_eq : Q_k = W_k.unitary * (1 - (2 : ℂ) • Matrix.vecMulVec (zeroKet k) (star (zeroKet k))) *
        star W_k.unitary * (1 - (2 : ℂ) • P_good) := by
      simp only [Q_k, hP0_eq]
    rw [← hQk_eq] at hAA
    -- Bound the amplitude amplification error: |π/2 - (2r+1) arcsin p'| ≤ 802 * (1/2)^(2n)
    have hAA_err : |Real.pi / 2 - (2 * (r : ℝ) + 1) * Real.arcsin p'| ≤ 802 * ((1 : ℝ) / 2) ^ (2 * n) := by
      have hpi2 : Real.pi / 2 = (2 * (r : ℝ) + 1) * Real.arcsin s_t := by
        rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
        dsimp [α_t]; field_simp [show (2 * (r : ℝ) + 1) ≠ 0 by positivity]
      rw [hpi2, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (r : ℝ) + 1), abs_sub_comm]
      have hlip := Theorem3Proof.arcsin_lip (le_of_lt hp'_pos) hp'_le34 (le_of_lt hs_pos) (by linarith)
      have hr_le : (r : ℝ) ≤ 200 := by exact_mod_cast hr_le200
      calc (2 * (r : ℝ) + 1) * |Real.arcsin p' - Real.arcsin s_t|
          ≤ (2 * (r : ℝ) + 1) * (2 * |p' - s_t|) := mul_le_mul_of_nonneg_left hlip (by positivity)
        _ ≤ 401 * (2 * ((1 : ℝ) / 2) ^ (2 * n)) := by nlinarith
        _ = 802 * ((1 : ℝ) / 2) ^ (2 * n) := by ring
    -- Bound direction error: ‖g_hat' - unit_phase • padZero (a+3) (gradState n)‖ ≤ 200 * (1/2)^(2n)
    let phase_c : ℂ := ((-1 : ℂ) ^ r) * (c00 / (‖c00‖ : ℂ)) * (gammaC c₀ n / (‖gammaC c₀ n‖ : ℂ)) *
      Complex.exp (-((Real.pi * (1 - ((1 : ℝ) / 2) ^ n) : ℝ) : ℂ) * Complex.I)
    have hphase_norm : ‖phase_c‖ = 1 := by
      dsimp [phase_c]
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div,
        Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (ne_of_gt hc00_pos), div_self (ne_of_gt (by linarith : 0 < ‖gammaC c₀ n‖))]
      rw [show -((Real.pi * (1 - ((1 : ℝ) / 2) ^ n) : ℝ) : ℂ) * Complex.I =
        ((-(Real.pi * (1 - ((1 : ℝ) / 2) ^ n)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rcases Theorem3Proof.unit_complex_eq_exp phase_c hphase_norm with ⟨φ_final, hφ_final⟩
    have hdir_err : ‖((-1 : ℂ) ^ r) • (((p'⁻¹ : ℝ) : ℂ) • act P_good (act W_k.unitary (zeroKet k))) -
        phase_c • padZero (a + 3) (gradState n)‖ ≤ 200 * ((1 : ℝ) / 2) ^ (2 * n) := by
      rw [hPg_act, smul_smul, smul_smul, ← Theorem3Proof.padZero_smul, ← Theorem3Proof.padZero_smul]
      have hgrad_sub : phase_c • gradState n =
          (((-1 : ℂ) ^ r) * (c00 / (‖c00‖ : ℂ))) • ((gammaC c₀ n / (‖gammaC c₀ n‖ : ℂ)) • gradExp n) := by
        rw [Theorem3Proof.gradExp_eq_phase_gradState, smul_smul, smul_smul]
      have hlhs_eq : (((-1 : ℂ) ^ r) * ((p'⁻¹ : ℝ) : ℂ) * c00) • g_W =
          (((-1 : ℂ) ^ r) * (c00 / (‖c00‖ : ℂ))) • (((p⁻¹ : ℝ) : ℂ) • g_W) := by
        rw [smul_smul]; congr 1
        rw [hp'_eq]
        push_cast
        have h1 : (‖c00‖ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hc00_pos
        have h2 : (p : ℂ) ≠ 0 := by exact_mod_cast (by linarith : p ≠ 0)
        field_simp
      have hpad_sub : padZero (a + 3) ((((-1 : ℂ) ^ r) * ((p'⁻¹ : ℝ) : ℂ) * c00) • g_W) -
          padZero (a + 3) (phase_c • gradState n) =
          padZero (a + 3) ((((-1 : ℂ) ^ r) * ((p'⁻¹ : ℝ) : ℂ) * c00) • g_W - phase_c • gradState n) := by
        ext z; simp [padZero]; split_ifs <;> ring
      rw [hpad_sub, Theorem3Proof.norm_padZero, hlhs_eq, hgrad_sub, ← smul_sub, norm_smul]
      have hpre : ‖((-1 : ℂ) ^ r) * (c00 / (‖c00‖ : ℂ))‖ = 1 := by
        simp [div_self (ne_of_gt hc00_pos)]
      rw [hpre, one_mul]
      have hdd := Theorem3Proof.norm_dir_diff g_W (gradExp n) (gammaC c₀ n)
        (by linarith) (by linarith) (Theorem3Proof.norm_gradExp n)
      calc ‖((p⁻¹ : ℝ) : ℂ) • g_W - (gammaC c₀ n / (‖gammaC c₀ n‖ : ℂ)) • gradExp n‖
          ≤ 2 * ‖g_W - gammaC c₀ n • gradExp n‖ / ‖gammaC c₀ n‖ := hdd
        _ ≤ 2 * ((1 : ℝ) / 2) ^ (2 * n) / 0.01 := by
            apply div_le_div₀ (by positivity) (by linarith) (by norm_num) hγ_ge
        _ = 200 * ((1 : ℝ) / 2) ^ (2 * n) := by ring
    -- Combine hAA + hdir_err on Qubits (k + s) and cast to Qubits (n + a')
    have hks_err : ‖act U_ks.unitary (zeroKet (k + s)) -
        phase_c • padZero s (padZero (a + 3) (gradState n))‖ ≤ ((1 : ℝ) / 2) ^ n := by
      rw [hUks_act, ← Theorem3Proof.padZero_smul]
      have hsub : padZero s (act (Q_k ^ r) (act W_k.unitary (zeroKet k))) -
          padZero s (phase_c • padZero (a + 3) (gradState n)) =
          padZero s (act (Q_k ^ r) (act W_k.unitary (zeroKet k)) -
            phase_c • padZero (a + 3) (gradState n)) := by
        ext z
        simp only [WithLp.ofLp_sub, Pi.sub_apply, padZero, WithLp.ofLp_toLp]
        have hk_eq : (∀ i : Fin s, z (Fin.natAdd (n + (a + 3)) i) = false) ↔
            (∀ i : Fin s, z (Fin.natAdd k i) = false) := by
          constructor <;> (intro h i; convert h i using 2; apply Fin.ext; simp [k]; omega)
        split_ifs <;> simp_all
      rw [hsub, Theorem3Proof.norm_padZero]
      have htri : ‖act (Q_k ^ r) (act W_k.unitary (zeroKet k)) -
            phase_c • padZero (a + 3) (gradState n)‖ ≤
          ‖act (Q_k ^ r) (act W_k.unitary (zeroKet k)) -
            ((-1 : ℂ) ^ r) • (((p'⁻¹ : ℝ) : ℂ) • act P_good (act W_k.unitary (zeroKet k)))‖ +
          ‖((-1 : ℂ) ^ r) • (((p'⁻¹ : ℝ) : ℂ) • act P_good (act W_k.unitary (zeroKet k))) -
            phase_c • padZero (a + 3) (gradState n)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hpow_le : 1002 * ((1 : ℝ) / 2) ^ (2 * n) ≤ ((1 : ℝ) / 2) ^ n := by
        rw [show ((1 : ℝ) / 2) ^ (2 * n) = ((1 : ℝ) / 2) ^ n * ((1 : ℝ) / 2) ^ n by
          rw [← pow_add, two_mul], ← mul_assoc]
        have h12 : ((1 : ℝ) / 2) ^ n ≤ ((1 : ℝ) / 2) ^ 12 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hsmall
        have h1002 : 1002 * ((1 : ℝ) / 2) ^ n ≤ 1 := by
          calc 1002 * ((1 : ℝ) / 2) ^ n ≤ 1002 * ((1 : ℝ) / 2) ^ 12 :=
                mul_le_mul_of_nonneg_left h12 (by norm_num)
            _ ≤ 1 := by norm_num
        calc (1002 * ((1 : ℝ) / 2) ^ n) * ((1 : ℝ) / 2) ^ n
            ≤ 1 * ((1 : ℝ) / 2) ^ n := mul_le_mul_of_nonneg_right h1002 (by positivity)
          _ = ((1 : ℝ) / 2) ^ n := one_mul _
      have hAA' : ‖act (Q_k ^ r) (act W_k.unitary (zeroKet k)) -
            ((-1 : ℂ) ^ r) • (((p'⁻¹ : ℝ) : ℂ) • act P_good (act W_k.unitary (zeroKet k)))‖ ≤
          802 * ((1 : ℝ) / 2) ^ (2 * n) := le_trans hAA hAA_err
      linarith only [htri, hAA', hdir_err, hpow_le]
    refine ⟨a', U_final, φ_final, le_trans hU_size (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)), ?_⟩
    rw [← hφ_final]
    -- Show act U_final.unitary (zeroKet (n + a')) corresponds to act U_ks.unitary (zeroKet (k + s)) under castEmb
    have hfinal_eq : ‖act U_final.unitary (zeroKet (n + a')) - phase_c • padZero a' (gradState n)‖ =
        ‖act U_ks.unitary (zeroKet (k + s)) - phase_c • padZero s (padZero (a + 3) (gradState n))‖ := by
      let e : Fin (n + a') ≃ Fin (k + s) := (Fin.castOrderIso hdim).symm.toEquiv
      have hsq : ‖act U_final.unitary (zeroKet (n + a')) - phase_c • padZero a' (gradState n)‖ ^ 2 =
          ‖act U_ks.unitary (zeroKet (k + s)) - phase_c • padZero s (padZero (a + 3) (gradState n))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        let eqv : Qubits (k + s) ≃ Qubits (n + a') := Equiv.piCongrLeft' (fun _ => Bool) e.symm
        rw [← Equiv.sum_comp eqv]
        apply Finset.sum_congr rfl
        intro z _
        congr 2
        have hact_eq : (act U_final.unitary (zeroKet (n + a'))) (eqv z) =
            (act U_ks.unitary (zeroKet (k + s))) z := by
          simp only [U_final, Theorem3Proof.embedCircuit_unitary, act, embedOp, Matrix.mulVec,
            dotProduct, Matrix.of_apply, zeroKet, ket, PiLp.single_apply, WithLp.ofLp_toLp]
          rw [Finset.sum_eq_single (fun _ => false), Finset.sum_eq_single (fun _ => false)]
          · simp only [↓reduceIte, mul_one]
            have hrange : ∀ a : Fin (n + a'), a ∉ Set.range castEmb → eqv z a = false := by
              intro a ha
              exact absurd ⟨e a, by simp [castEmb, e]⟩ ha
            rw [if_pos hrange]
            congr 1
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hpad_eq : (phase_c • padZero a' (gradState n)) (eqv z) =
            (phase_c • padZero s (padZero (a + 3) (gradState n))) z := by
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, padZero, WithLp.ofLp_toLp]
          congr 1
          rw [mul_assoc]
          have hdata : (fun i : Fin n => eqv z (Fin.castAdd a' i)) =
              (fun i : Fin n => z (Fin.castAdd s (Fin.castAdd (a + 3) i))) := by
            funext i; simp only [eqv, e, Equiv.piCongrLeft'_apply, Equiv.symm_symm,
              RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]
            exact congrArg z (Fin.ext (by simp))
          rw [hdata]
          congr 1
          by_cases ha1 : ∀ i : Fin (a + 3), z (Fin.castAdd s (Fin.natAdd n i)) = false
          · by_cases hs1 : ∀ i : Fin s, z (Fin.natAdd (n + (a + 3)) i) = false
            · have ha' : ∀ i : Fin a', eqv z (Fin.natAdd n i) = false := by
                intro i
                simp only [eqv, e, Equiv.piCongrLeft'_apply]
                refine Fin.addCases (fun j => ?_) (fun j => ?_) i
                · convert ha1 j using 2; apply Fin.ext; simp
                · convert hs1 j using 2; apply Fin.ext; simp; omega
              simp [ha1, hs1, ha']
            · have hnot : ¬ ∀ i : Fin a', eqv z (Fin.natAdd n i) = false := by
                intro h; apply hs1; intro j
                have := h (Fin.natAdd (a + 3) j)
                simp only [eqv, e, Equiv.piCongrLeft'_apply] at this
                convert this using 2; apply Fin.ext; simp; omega
              simp [ha1, hs1, hnot]
          · have hnot : ¬ ∀ i : Fin a', eqv z (Fin.natAdd n i) = false := by
              intro h; apply ha1; intro j
              have := h (Fin.castAdd s j)
              simp only [eqv, e, Equiv.piCongrLeft'_apply] at this
              convert this using 2; apply Fin.ext; simp
            simp [ha1, hnot]
        simp only [WithLp.ofLp_sub, Pi.sub_apply, hact_eq, hpad_eq]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [hfinal_eq]
    exact hks_err
