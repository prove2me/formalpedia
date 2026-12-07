-- Prove2me | solution 1 for SmallBiasPRF.lemma_16
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:36:31.800601+00:00
-- url     : https://prove2.me/submissions/1dd8fb84-2d24-47e8-a982-7511484f555e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_23.hex_79.Def_SmallBiasPRF_GeneratesBiasedSpace
import Definitions.hex_56.hex_21.Def_SmallBiasPRF_HasMinRelDist
import Definitions.hex_27.hex_f3.Def_SmallBiasPRF_KB
import Definitions.hex_2e.hex_71.Def_SmallBiasPRF_statePoly
import Theorems.hex_d2.hex_b2.Thm_SmallBiasPRF_lemma_28
import Theorems.hex_81.hex_f5.Thm_SmallBiasPRF_lemma_29

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator Matrix

namespace SB15

open SmallBiasPRF

section bridge
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma nsq (y : ι → ℝ) : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ ι)‖ ^ 2 = y ⬝ᵥ y := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

lemma bridge2 (A : Matrix ι ι ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x : ι → ℝ, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ c ^ 2 * (x ⬝ᵥ x)) : ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc (fun x => ?_)
  have hx := h (WithLp.ofLp x)
  have e1 : ‖x‖ ^ 2 = WithLp.ofLp x ⬝ᵥ WithLp.ofLp x := by
    rw [← nsq]
  have e2 : ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A x‖ ^ 2
      = (A *ᵥ WithLp.ofLp x) ⬝ᵥ (A *ᵥ WithLp.ofLp x) := by
    rw [← nsq]; rfl
  rw [← e1, ← e2, ← mul_pow] at hx
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num) |>.1 hx

end bridge

variable {n m₁ : ℕ}

theorem Lambda_abs {α : Type*} (B : Finset α) (S : α → ZMod 3) : |Lambda B S| ≤ 1 := by
  unfold Lambda
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
  have h1 : |∑ ρ : ZMod 3, ∏ a ∈ B, (-1 : ℝ) ^ (S a + ρ).val| ≤ ∑ _ρ : ZMod 3, (1 : ℝ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ρ _ => ?_)
    rw [Finset.abs_prod]
    refine le_of_eq (Finset.prod_eq_one fun a _ => ?_)
    rw [abs_pow, abs_neg, abs_one, one_pow]
  have h2 : ∑ _ρ : ZMod 3, (1 : ℝ) = 3 := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card]; norm_num
  rw [h2] at h1
  linarith

theorem DB_norm (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2))
    (A : Finset (Fin n → ZMod 2)) (B : Finset A) : ‖DB H A B‖ ≤ 1 := by
  unfold DB
  rw [Matrix.l2_opNorm_diagonal]
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro S
  rw [Real.norm_eq_abs, abs_pow]
  have := Lambda_abs B (S : A → ZMod 3)
  exact pow_le_one₀ (abs_nonneg _) this

theorem Qx_mulVec (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2))
    (A : Finset (Fin n → ZMod 2)) (x : Fin m₁) (f : stateSpace H A → ℝ) (S : stateSpace H A) :
    (Qx H A x *ᵥ f) S = (1 / 3 : ℝ) * ∑ ρ : ZMod 3,
      f (S + ρ • (⟨updVec H A x, Submodule.subset_span ⟨x, rfl⟩⟩ : stateSpace H A)) := by
  classical
  set u : stateSpace H A := ⟨updVec H A x, Submodule.subset_span ⟨x, rfl⟩⟩ with hu
  have hQ : ∀ S' : stateSpace H A, Qx H A x S S'
      = (1 / 3 : ℝ) * ∑ ρ : ZMod 3, if S + ρ • u = S' then (1 : ℝ) else 0 := by
    intro S'
    unfold Qx
    congr 1
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have : ((S : A → ZMod 3) + ρ • updVec H A x = (S' : A → ZMod 3)) ↔ S + ρ • u = S' := by
      constructor
      · intro h; exact Subtype.ext h
      · intro h; exact congrArg Subtype.val h
    simp only [this]
  simp only [Matrix.mulVec, dotProduct, hQ]
  simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp

theorem Qx_norm (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2))
    (A : Finset (Fin n → ZMod 2)) (x : Fin m₁) : ‖Qx H A x‖ ≤ 1 := by
  classical
  refine bridge2 _ 1 zero_le_one (fun f => ?_)
  set u : stateSpace H A := ⟨updVec H A x, Submodule.subset_span ⟨x, rfl⟩⟩ with hu
  rw [one_pow, one_mul]
  simp only [dotProduct, Qx_mulVec]
  have hpt : ∀ S : stateSpace H A,
      ((1 / 3 : ℝ) * ∑ ρ : ZMod 3, f (S + ρ • u)) * ((1 / 3 : ℝ) * ∑ ρ : ZMod 3, f (S + ρ • u))
        ≤ (1 / 3 : ℝ) * ∑ ρ : ZMod 3, f (S + ρ • u) * f (S + ρ • u) := by
    intro S
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod 3)))
      (f := fun ρ => f (S + ρ • u))
    rw [Finset.card_univ, ZMod.card] at h
    have h' : (∑ ρ : ZMod 3, f (S + ρ • u)) ^ 2 ≤ 3 * ∑ ρ : ZMod 3, f (S + ρ • u) ^ 2 := by
      exact_mod_cast h
    simp only [sq] at h'
    nlinarith
  refine le_trans (Finset.sum_le_sum fun S _ => hpt S) ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hshift : ∀ ρ : ZMod 3, ∑ S : stateSpace H A, f (S + ρ • u) * f (S + ρ • u)
      = ∑ S : stateSpace H A, f S * f S := by
    intro ρ
    exact Fintype.sum_equiv (Equiv.addRight (ρ • u)) _ _ (fun S => rfl)
  rw [Finset.sum_congr rfl (fun ρ _ => hshift ρ), Finset.sum_const, Finset.card_univ, ZMod.card]
  rw [nsmul_eq_mul]
  push_cast
  linarith [show (1 / 3 : ℝ) * (3 * ∑ S : stateSpace H A, f S * f S)
    = ∑ S : stateSpace H A, f S * f S by ring]

theorem Qavg_norm [NeZero m₁] (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2))
    (A : Finset (Fin n → ZMod 2)) : ‖Qavg H A‖ ≤ 1 := by
  unfold Qavg
  rw [norm_smul, Real.norm_eq_abs, Fintype.card_fin]
  have hm : (0 : ℝ) < m₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m₁)
  rw [abs_of_pos (inv_pos.2 hm)]
  have h1 : ‖∑ x, Qx H A x‖ ≤ ∑ _x : Fin m₁, (1 : ℝ) :=
    le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun x _ => Qx_norm H A x)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  calc (m₁ : ℝ)⁻¹ * ‖∑ x, Qx H A x‖ ≤ (m₁ : ℝ)⁻¹ * m₁ :=
        mul_le_mul_of_nonneg_left h1 (inv_pos.2 hm).le
    _ = 1 := inv_mul_cancel₀ hm.ne'

end SB15

namespace SB13
open SmallBiasPRF

lemma pmf_sum_one {K : Type*} [Fintype K] (ν : PMF K) : ∑ κ, (ν κ).toReal = 1 := by
  have h := PMF.tsum_coe ν
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top ν a), h]
  rfl

lemma var_expand {K : Type*} [Fintype K] (p f : K → ℝ) (μ : ℝ) :
    ∑ κ, p κ * (f κ - μ) ^ 2 =
      ∑ κ, p κ * f κ ^ 2 - 2 * μ * (∑ κ, p κ * f κ) + μ ^ 2 * ∑ κ, p κ := by
  have h : ∀ κ, p κ * (f κ - μ) ^ 2 = p κ * f κ ^ 2 - 2 * μ * (p κ * f κ) + μ ^ 2 * p κ := by
    intro κ; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

lemma jensen_pmf {K : Type*} [Fintype K] (ν : PMF K) (f : K → ℝ) :
    (pmfExp ν f) ^ 2 ≤ pmfExp ν (fun κ => f κ ^ 2) := by
  unfold pmfExp
  have h : 0 ≤ ∑ κ, (ν κ).toReal * (f κ - ∑ κ, (ν κ).toReal * f κ) ^ 2 :=
    Finset.sum_nonneg fun κ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  rw [var_expand, pmf_sum_one] at h
  nlinarith [h]

lemma pmf_mono {K : Type*} [Fintype K] (ν : PMF K) (f g : K → ℝ) (h : ∀ κ, f κ ≤ g κ) :
    pmfExp ν f ≤ pmfExp ν g :=
  Finset.sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left (h κ) ENNReal.toReal_nonneg

lemma jensen_uavg {α : Type*} [Fintype α] (f : α → ℝ) :
    (uavg f) ^ 2 ≤ uavg (fun a => f a ^ 2) := by
  unfold uavg
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
  · simp [h]
  · have hc : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast h
    rw [div_pow, div_le_div_iff₀ (by positivity) hc]
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset α)) (f := f)
    rw [Finset.card_univ] at h1
    calc (∑ a, f a) ^ 2 * (Fintype.card α : ℝ)
        ≤ ((Fintype.card α : ℝ) * ∑ a, f a ^ 2) * (Fintype.card α : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hc.le
      _ = (∑ a, f a ^ 2) * (Fintype.card α : ℝ) ^ 2 := by ring

lemma uavg_nonneg {α : Type*} [Fintype α] (f : α → ℝ) (h : ∀ a, 0 ≤ f a) : 0 ≤ uavg f :=
  div_nonneg (Finset.sum_nonneg fun a _ => h a) (Nat.cast_nonneg _)

lemma rowsum_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (i : ι) :
    ∑ T, M i T ≤ ‖M‖ * √(Fintype.card ι : ℝ) := by
  have h := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 (fun _ : ι => (1 : ℝ)))
  have h1 : ‖(WithLp.toLp 2 (fun _ : ι => (1 : ℝ)) : EuclideanSpace ℝ ι)‖ =
      √(Fintype.card ι : ℝ) := by
    rw [EuclideanSpace.norm_eq]; simp
  rw [h1] at h
  refine le_trans ?_ h
  refine le_trans ?_ (PiLp.norm_apply_le _ i)
  rw [Real.norm_eq_abs]
  refine le_trans (le_of_eq ?_) (le_abs_self _)
  simp [Matrix.mulVec, dotProduct]

variable {n m₁ : ℕ} (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2))
  (A : Finset (Fin n → ZMod 2))

lemma upd_mem (x : Fin m₁) : updVec H A x ∈ stateSpace H A :=
  Submodule.subset_span ⟨x, rfl⟩

/-- One update step inside the state space. -/
def add (S : stateSpace H A) (ρ : ZMod 3) (x : Fin m₁) : stateSpace H A :=
  ⟨(S : A → ZMod 3) + ρ • updVec H A x,
    Submodule.add_mem _ S.2 (Submodule.smul_mem _ _ (upd_mem H A x))⟩

lemma Q_sum (x : Fin m₁) (S : stateSpace H A) (g : stateSpace H A → ℝ) :
    ∑ T, Qx H A x S T * g T = (1 / 3 : ℝ) * ∑ ρ : ZMod 3, g (add H A S ρ x) := by
  classical
  have hQ : ∀ T, Qx H A x S T =
      (1 / 3 : ℝ) * ∑ ρ : ZMod 3, if add H A S ρ x = T then (1 : ℝ) else 0 := by
    intro T
    unfold Qx
    rw [Finset.card_filter]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    by_cases h : (S : A → ZMod 3) + ρ • updVec H A x = T
    · rw [if_pos h, if_pos (Subtype.ext h)]
    · rw [if_neg h, if_neg (fun h' => h (congrArg Subtype.val h'))]
  calc ∑ T, Qx H A x S T * g T
      = ∑ T, ∑ ρ : ZMod 3, (1 / 3 : ℝ) * (if add H A S ρ x = T then g T else 0) := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [hQ, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        split_ifs <;> ring
    _ = ∑ ρ : ZMod 3, ∑ T, (1 / 3 : ℝ) * (if add H A S ρ x = T then g T else 0) :=
        Finset.sum_comm
    _ = ∑ ρ : ZMod 3, (1 / 3 : ℝ) * g (add H A S ρ x) := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [← Finset.mul_sum, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    _ = _ := by rw [Finset.mul_sum]

/-- State after `j+1` steps from `S0`. -/
def stt (m : ℕ) (x : Fin m → Fin m₁) (S0 : A → ZMod 3) (w : Fin m → ZMod 3) (j : Fin m) :
    A → ZMod 3 :=
  S0 + ∑ i, if i ≤ j then w i • updVec H A (x i) else 0

lemma main : ∀ (m : ℕ) (B : Fin m → Finset A) (x : Fin m → Fin m₁) (S0 : stateSpace H A),
    uavg (fun w : Fin m → ZMod 3 => ∏ j, Lambda (B j) (stt H A m x S0 w j) ^ 2) =
      ∑ T, (List.ofFn fun j => KBx H A (B j) (x j)).prod S0 T := by
  classical
  intro m
  induction m with
  | zero =>
    intro B x S0
    simp [uavg, Matrix.one_apply]
  | succ m ih =>
    intro B x S0
    have hstep : ∀ (ρ : ZMod 3) (w' : Fin m → ZMod 3),
        ∏ j, Lambda (B j) (stt H A (m + 1) x S0 (Fin.cons ρ w') j) ^ 2 =
          Lambda (B 0) (add H A S0 ρ (x 0) : A → ZMod 3) ^ 2 *
            ∏ j : Fin m, Lambda (B j.succ)
              (stt H A m (fun i => x i.succ) (add H A S0 ρ (x 0)) w' j) ^ 2 := by
      intro ρ w'
      rw [Fin.prod_univ_succ]
      congr 1
      · congr 2
        unfold stt
        rw [Fin.sum_univ_succ]
        simp [add]
      · refine Finset.prod_congr rfl fun j _ => ?_
        congr 2
        unfold stt
        rw [Fin.sum_univ_succ]
        simp [add, Fin.succ_le_succ_iff, add_assoc]
    have ih' : ∀ (B : Fin m → Finset A) (x : Fin m → Fin m₁) (S0 : stateSpace H A),
        ∑ w : Fin m → ZMod 3, ∏ j, Lambda (B j) (stt H A m x S0 w j) ^ 2 =
          (3 : ℝ) ^ m * ∑ T, (List.ofFn fun j => KBx H A (B j) (x j)).prod S0 T := by
      intro B x S0
      have h := ih B x S0
      unfold uavg at h
      rw [← h]
      have hc : (Fintype.card (Fin m → ZMod 3) : ℝ) = (3 : ℝ) ^ m := by
        simp [ZMod.card]
      rw [hc]
      field_simp
    have hc : (Fintype.card (Fin (m + 1) → ZMod 3) : ℝ) = (3 : ℝ) ^ (m + 1) := by
      simp [ZMod.card]
    unfold uavg
    rw [hc, ← (Fin.consEquiv (fun _ : Fin (m + 1) => ZMod 3)).sum_comp, Fintype.sum_prod_type]
    have e1 : ∀ (ρ : ZMod 3) (w' : Fin m → ZMod 3),
        (Fin.consEquiv (fun _ : Fin (m + 1) => ZMod 3)) (ρ, w') = Fin.cons ρ w' := fun _ _ => rfl
    simp only [e1, hstep, ← Finset.mul_sum, ih']
    -- right-hand side
    rw [List.ofFn_succ, List.prod_cons]
    have e2 : ∀ T, (KBx H A (B 0) (x 0) *
          (List.ofFn fun j : Fin m => KBx H A (B j.succ) (x j.succ)).prod) S0 T =
        ∑ V, Qx H A (x 0) S0 V * (Lambda (B 0) (V : A → ZMod 3) ^ 2 *
          (List.ofFn fun j : Fin m => KBx H A (B j.succ) (x j.succ)).prod V T) := by
      intro T
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun V _ => ?_
      unfold KBx DB
      rw [Matrix.mul_diagonal]
      ring
    simp only [e2]
    rw [Finset.sum_comm]
    have e3 : ∀ V, ∑ T, Qx H A (x 0) S0 V * (Lambda (B 0) (V : A → ZMod 3) ^ 2 *
          (List.ofFn fun j : Fin m => KBx H A (B j.succ) (x j.succ)).prod V T) =
        Qx H A (x 0) S0 V * (Lambda (B 0) (V : A → ZMod 3) ^ 2 *
          ∑ T, (List.ofFn fun j : Fin m => KBx H A (B j.succ) (x j.succ)).prod V T) := by
      intro V
      rw [Finset.mul_sum, Finset.mul_sum]
    simp only [e3]
    rw [Q_sum H A (x 0) S0 (fun V => Lambda (B 0) (V : A → ZMod 3) ^ 2 *
          ∑ T, (List.ofFn fun j : Fin m => KBx H A (B j.succ) (x j.succ)).prod V T)]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    field_simp
    ring

lemma stateVec_eq {m₂ : ℕ} (π : Fin m₂ → Fin m₁) (w : Fin m₂ → ZMod 3) (j : Fin m₂) :
    stateVec H A π w j = stt H A m₂ π ((0 : stateSpace H A) : A → ZMod 3) w j := by
  classical
  unfold stateVec stt
  rw [Submodule.coe_zero, zero_add, ← Finset.sum_filter]
  congr 1
  ext i
  simp

lemma card_le : (Fintype.card (stateSpace H A) : ℝ) ≤ (3 : ℝ) ^ m₁ := by
  classical
  have h1 : Module.finrank (ZMod 3) (stateSpace H A) ≤ m₁ := by
    have h := finrank_span_finset_le_card (R := ZMod 3)
      ((Finset.univ : Finset (Fin m₁)).image (updVec H A))
    have h2 : ((Finset.univ : Finset (Fin m₁)).image (updVec H A)).card ≤ m₁ := by
      refine le_trans Finset.card_image_le ?_
      simp
    have h3 : Set.finrank (ZMod 3) (((Finset.univ : Finset (Fin m₁)).image (updVec H A) :
        Finset (A → ZMod 3)) : Set (A → ZMod 3)) = Module.finrank (ZMod 3) (stateSpace H A) := by
      unfold Set.finrank stateSpace
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    omega
  have h4 : Fintype.card (stateSpace H A) = 3 ^ Module.finrank (ZMod 3) (stateSpace H A) := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 3), Nat.card_zmod]
  rw [h4]
  push_cast
  exact pow_le_pow_right₀ (by norm_num) h1

end SB13

namespace SB16
open SmallBiasPRF

/-- Schur test with a positive weight. -/
lemma schur {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (ψ : ι → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hK : ∀ i j, 0 ≤ K i j) (hψ : ∀ i, 0 < ψ i)
    (hR : ∀ i, ∑ j, K i j * ψ j ≤ c * ψ i) (hC : ∀ j, ∑ i, K i j * ψ i ≤ c * ψ j) :
    ‖K‖ ≤ c := by
  apply SB15.bridge2 K c hc
  intro f
  have h1 : ∀ i, (∑ j, K i j * f j) ^ 2 ≤ c * ψ i * ∑ j, K i j * (f j ^ 2 / ψ j) := by
    intro i
    have hg : 0 ≤ ∑ j, K i j * (f j ^ 2 / ψ j) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hK i j) (div_nonneg (sq_nonneg _) (hψ j).le)
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset ι)
      (r := fun j => K i j * f j) (f := fun j => K i j * ψ j)
      (g := fun j => K i j * (f j ^ 2 / ψ j))
      (fun j _ => mul_nonneg (hK i j) (hψ j).le)
      (fun j _ => mul_nonneg (hK i j) (div_nonneg (sq_nonneg _) (hψ j).le))
      (fun j _ => le_of_eq (by
        have := (hψ j).ne'
        field_simp))
    exact hcs.trans (mul_le_mul_of_nonneg_right (hR i) hg)
  have h2 : ∑ i, c * ψ i * ∑ j, K i j * (f j ^ 2 / ψ j) =
      c * ∑ j, (f j ^ 2 / ψ j) * ∑ i, K i j * ψ i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have h3 : ∑ j, (f j ^ 2 / ψ j) * ∑ i, K i j * ψ i ≤ ∑ j, c * f j ^ 2 := by
    refine Finset.sum_le_sum fun j _ => ?_
    have h := mul_le_mul_of_nonneg_left (hC j) (div_nonneg (sq_nonneg (f j)) (hψ j).le)
    refine h.trans (le_of_eq ?_)
    have := (hψ j).ne'
    field_simp
  calc (K *ᵥ f) ⬝ᵥ (K *ᵥ f) = ∑ i, (∑ j, K i j * f j) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, sq]
    _ ≤ ∑ i, c * ψ i * ∑ j, K i j * (f j ^ 2 / ψ j) := Finset.sum_le_sum fun i _ => h1 i
    _ = c * ∑ j, (f j ^ 2 / ψ j) * ∑ i, K i j * ψ i := h2
    _ ≤ c * ∑ j, c * f j ^ 2 := mul_le_mul_of_nonneg_left h3 hc
    _ = c ^ 2 * (f ⬝ᵥ f) := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

lemma exists_omega : ∃ ω : AlgebraicClosure (ZMod 2), ω ^ 2 + ω + 1 = 0 := by
  have hdeg : ((Polynomial.X : Polynomial (AlgebraicClosure (ZMod 2))) ^ 2 +
      (Polynomial.X + Polynomial.C 1)).degree ≠ 0 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt
      (by rw [Polynomial.degree_X_pow, Polynomial.degree_X_add_C]; norm_num),
      Polynomial.degree_X_pow]
    norm_num
  obtain ⟨ω, h⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨ω, ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at h
  rw [add_assoc]
  exact h

variable {n m₁ : ℕ} (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2))
  (A : Finset (Fin n → ZMod 2)) (B : Finset A)

/-- The active set as a set of inputs. -/
def Bp : Finset (Fin n → ZMod 2) := B.map (Function.Embedding.subtype _)

/-- Extension of a state on `A` by zero. -/
def ext (S : A → ZMod 3) : (Fin n → ZMod 2) → ZMod 3 := by
  classical
  exact fun a => if h : a ∈ A then S ⟨a, h⟩ else 0

lemma mem_Bp {a : Fin n → ZMod 2} (ha : a ∈ Bp A B) : a ∈ A := by
  unfold Bp at ha
  rw [Finset.mem_map] at ha
  obtain ⟨b, _, rfl⟩ := ha
  exact b.2

lemma ext_coe (S : A → ZMod 3) (a : A) : ext A S a.1 = S a := by
  unfold ext
  rw [dif_pos a.2]

lemma Lambda_ext (S : A → ZMod 3) : Lambda (Bp A B) (ext A S) = Lambda B S := by
  unfold Lambda Bp
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Function.Embedding.subtype_apply, ext_coe]

lemma Lambda_congr {α : Type*} (B : Finset α) (f g : α → ZMod 3) (h : ∀ a ∈ B, f a = g a) :
    Lambda B f = Lambda B g := by
  unfold Lambda
  congr 1
  exact Finset.sum_congr rfl fun ρ _ => Finset.prod_congr rfl fun a ha => by rw [h a ha]

lemma Psi_congr {B' : Finset (Fin n → ZMod 2)} {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] (X : Module.Basis ι (ZMod 2) (Module.Dual (ZMod 2) (VB B'))) (ω : K)
    (f g : (Fin n → ZMod 2) → ZMod 3) (h : ∀ a ∈ B', f a = g a) :
    Psi X ω f = Psi X ω g := by
  have hs : statePoly X ω f = statePoly X ω g := by
    unfold statePoly
    exact Finset.sum_congr rfl fun a _ => by rw [h a.1 a.2]
  unfold Psi gap
  rw [hs]

lemma ext_add (S : stateSpace H A) (ρ : ZMod 3) (x : Fin m₁) (a : Fin n → ZMod 2)
    (ha : a ∈ Bp A B) :
    ext A (SB13.add H A S ρ x : A → ZMod 3) a =
      addUpd (ext A S) ρ (updOfDual (codeFunctional H (Bp A B) x)) a := by
  have hA := mem_Bp A B ha
  have hV : a ∈ VB (Bp A B) := Submodule.subset_span ha
  unfold ext addUpd updOfDual
  rw [dif_pos hA]
  beta_reduce
  rw [dif_pos hA, dif_pos hV]
  rfl

lemma KB_apply (S T : stateSpace H A) :
    KB H A B S T = ((m₁ : ℝ)⁻¹ * ∑ x, Qx H A x S T) * Lambda B (T : A → ZMod 3) ^ 2 := by
  unfold KB DB Qavg
  rw [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Fintype.card_fin]

lemma Qx_nonneg (x : Fin m₁) (S T : stateSpace H A) : 0 ≤ Qx H A x S T := by
  unfold Qx; positivity

lemma Qx_symm (x : Fin m₁) (S T : stateSpace H A) : Qx H A x S T = Qx H A x T S := by
  classical
  have h : (Finset.univ.filter fun ρ : ZMod 3 =>
        (S : A → ZMod 3) + ρ • updVec H A x = T).card =
      (Finset.univ.filter fun ρ : ZMod 3 => (T : A → ZMod 3) + ρ • updVec H A x = S).card := by
    refine Finset.card_bij (fun ρ _ => -ρ) ?_ ?_ ?_
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hρ.2, neg_smul, add_neg_cancel_right]
    · intro ρ _ ρ' _ h
      exact neg_injective h
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ
      refine ⟨-ρ, ?_, neg_neg ρ⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hρ.2, neg_smul, add_neg_cancel_right]
  unfold Qx
  rw [h]

lemma row [NeZero m₁] (g : stateSpace H A → ℝ) (S : stateSpace H A) :
    ∑ T, KB H A B S T * g T =
      uavg (fun x : Fin m₁ => uavg fun ρ : ZMod 3 =>
        Lambda B (SB13.add H A S ρ x : A → ZMod 3) ^ 2 * g (SB13.add H A S ρ x)) := by
  have e : ∀ T, KB H A B S T * g T =
      ∑ x, (m₁ : ℝ)⁻¹ * (Qx H A x S T * (Lambda B (T : A → ZMod 3) ^ 2 * g T)) := by
    intro T
    rw [KB_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [e]
  rw [Finset.sum_comm]
  unfold uavg
  rw [ZMod.card, Fintype.card_fin, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, SB13.Q_sum H A x S (fun T => Lambda B (T : A → ZMod 3) ^ 2 * g T)]
  push_cast
  ring

lemma col [NeZero m₁] (g : stateSpace H A → ℝ) (T : stateSpace H A) :
    ∑ S, KB H A B S T * g S =
      Lambda B (T : A → ZMod 3) ^ 2 * uavg (fun x : Fin m₁ => uavg fun ρ : ZMod 3 =>
        g (SB13.add H A T ρ x)) := by
  have e : ∀ S, KB H A B S T * g S =
      ∑ x, (m₁ : ℝ)⁻¹ * Lambda B (T : A → ZMod 3) ^ 2 * (Qx H A x T S * g S) := by
    intro S
    rw [KB_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [Qx_symm]; ring
  simp only [e]
  rw [Finset.sum_comm]
  unfold uavg
  rw [ZMod.card, Fintype.card_fin, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, SB13.Q_sum H A x T g]
  push_cast
  ring

end SB16

open SmallBiasPRF in
theorem solution (n m₁ : ℕ) [NeZero n] [NeZero m₁]
    (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2)) (hH : HasMinRelDist H (7 / 16))
    (A : Finset (Fin n → ZMod 2)) (B : Finset A) (hB : B.Nonempty) :
    ‖KB H A B‖ ≤ 95 / 96 := by
  classical
  have hB' : (SB16.Bp A B).Nonempty := by
    unfold SB16.Bp
    exact hB.map
  obtain ⟨ω, hω⟩ := SB16.exists_omega
  let X := Module.finBasis (ZMod 2) (Module.Dual (ZMod 2) (VB (SB16.Bp A B)))
  have key := fun S : stateSpace H A =>
    lemma_29 n (SB16.Bp A B) hB' X ω hω (SB16.ext A S)
      (fun x : Fin m₁ => codeFunctional H (SB16.Bp A B) x)
      (fun hgap => by
        have h := (lemma_28 n m₁ H hH (SB16.Bp A B) hB' X ω hω (SB16.ext A S) hgap).1
        rwa [Fintype.card_fin])
  have hL : ∀ (S : stateSpace H A) (ρ : ZMod 3) (x : Fin m₁),
      Lambda (SB16.Bp A B) (addUpd (SB16.ext A S) ρ
        (updOfDual (codeFunctional H (SB16.Bp A B) x))) =
      Lambda B (SB13.add H A S ρ x : A → ZMod 3) := by
    intro S ρ x
    rw [← SB16.Lambda_ext A B]
    exact SB16.Lambda_congr _ _ _ fun a ha => (SB16.ext_add H A B S ρ x a ha).symm
  have hP : ∀ (S : stateSpace H A) (ρ : ZMod 3) (x : Fin m₁),
      Psi X ω (addUpd (SB16.ext A S) ρ (updOfDual (codeFunctional H (SB16.Bp A B) x))) =
      Psi X ω (SB16.ext A (SB13.add H A S ρ x : A → ZMod 3)) := by
    intro S ρ x
    exact SB16.Psi_congr X ω _ _ fun a ha => (SB16.ext_add H A B S ρ x a ha).symm
  refine SB16.schur (KB H A B) (fun S => Psi X ω (SB16.ext A S)) (95 / 96) (by norm_num)
    ?_ ?_ ?_ ?_
  · intro S T
    rw [SB16.KB_apply]
    exact mul_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun x _ => SB16.Qx_nonneg H A x S T)) (sq_nonneg _)
  · intro S
    unfold Psi
    positivity
  · intro S
    rw [SB16.row H A B (fun T => Psi X ω (SB16.ext A T)) S]
    have h := (key S).1
    simp only [hL, hP] at h
    exact h
  · intro T
    rw [SB16.col H A B (fun S => Psi X ω (SB16.ext A S)) T]
    have h := (key T).2
    simp only [hP, SB16.Lambda_ext] at h
    exact h
