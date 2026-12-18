-- Prove2me | solution 1 for QMACollapse.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:58:43.998266+00:00
-- url     : https://prove2.me/submissions/39119d5c-a1c6-492a-b3ab-b3ab855cd510

import Mathlib
import Definitions.hex_e6.hex_8d.Def_QMACollapse_Claw
import Theorems.hex_1f.hex_6b.Thm_QMACollapse_eq_6

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem)

open QMACollapse
namespace L32Aux

/-- the hidden strings `x_{i, 1 - t_i}` -/
def hid {lam τ n : ℕ} (X : ClawRand lam τ n) (t : Basis τ) : Fin τ → Basis n :=
  fun i => X.2.1 i (!t i)

lemma hid_rh {lam τ n : ℕ} (X : ClawRand lam τ n) (t : Basis τ) (z : Fin τ → Basis n) :
    hid (replaceHidden X t z) t = z := by
  funext i; simp [hid, replaceHidden]

lemma rh_rh {lam τ n : ℕ} (X : ClawRand lam τ n) (t : Basis τ) (z : Fin τ → Basis n) :
    replaceHidden (replaceHidden X t z) t (hid X t) = X := by
  obtain ⟨k, x, kk⟩ := X
  simp only [replaceHidden, hid]
  congr 1
  congr 1
  funext i b
  by_cases hb : b = t i
  · simp [hb]
  · have : b = !t i := by cases b <;> cases h : t i <;> simp_all
    simp [hb, this]

/-- `(X, z) ↦ (X with hidden part z, hidden part of X)` is an involution. -/
def rhEquiv {lam τ n : ℕ} (t : Basis τ) :
    ClawRand lam τ n × (Fin τ → Basis n) ≃ ClawRand lam τ n × (Fin τ → Basis n) where
  toFun p := (replaceHidden p.1 t p.2, hid p.1 t)
  invFun p := (replaceHidden p.1 t p.2, hid p.1 t)
  left_inv p := by simp [rh_rh, hid_rh]
  right_inv p := by simp [rh_rh, hid_rh]

lemma avg_rh {lam τ n : ℕ} (t : Basis τ) (g : ClawRand lam τ n → ℝ) :
    avg g = avg (fun X => avg (fun z : Fin τ → Basis n => g (replaceHidden X t z))) := by
  unfold avg
  have hbij : ∑ X : ClawRand lam τ n, ∑ z : Fin τ → Basis n, g (replaceHidden X t z) =
      ∑ X : ClawRand lam τ n, ∑ _z : Fin τ → Basis n, g X := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (rhEquiv t) (fun p => g (replaceHidden p.1 t p.2)) (fun q => g q.1)
      (fun p => rfl)
  simp only [← Finset.mul_sum]
  rw [hbij]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hZ : (0 : ℝ) < (Fintype.card (Fin τ → Basis n) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [← Finset.mul_sum]
  field_simp

lemma normSq_eq {ι : Type} [Fintype ι] (x : EuclideanSpace ℂ ι) :
    ((‖x‖ ^ 2 : ℝ) : ℂ) = star (WithLp.ofLp x) ⬝ᵥ WithLp.ofLp x := by
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  simp only [dotProduct, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, Complex.conj_mul']
  push_cast
  rfl

lemma norm_act_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : EuclideanSpace ℂ ι) : ‖act U v‖ ^ 2 = ‖v‖ ^ 2 := by
  have h : ((‖act U v‖ ^ 2 : ℝ) : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [normSq_eq, normSq_eq]
    simp only [act, WithLp.ofLp_toLp]
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    have hU' : Uᴴ * U = 1 := by
      have := (Matrix.mem_unitaryGroup_iff').mp hU
      rwa [Matrix.star_eq_conjTranspose] at this
    rw [hU', Matrix.one_mulVec]
  exact_mod_cast h

lemma sum_append {p q : ℕ} (F : Basis (p + q) → ℝ) :
    ∑ e, F e = ∑ a : Basis p, ∑ b : Basis q, F (Fin.append a b) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv p q) _ _ (fun _ => rfl)).symm

lemma fst_append {p q : ℕ} (a : Basis p) (b : Basis q) : fstPart (Fin.append a b) = a := by
  funext i; simp [fstPart]
lemma snd_append {p q : ℕ} (a : Basis p) (b : Basis q) : sndPart (Fin.append a b) = b := by
  funext i; simp [sndPart]

lemma norm_tensorKet {a b : ℕ} (u : Ket a) (v : Ket b) :
    ‖tensorKet u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul_sum, sum_append]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [tensorKet, PiLp.toLp_apply, fst_append, snd_append, norm_mul, mul_pow]

lemma sum_basis1 (F : Basis 1 → ℝ) : ∑ b, F b = F (fun _ => false) + F (fun _ => true) := by
  have : (Finset.univ : Finset (Basis 1)) = {fun _ => false, fun _ => true} := by decide
  rw [this, Finset.sum_pair (by decide)]

lemma norm_clawKet {n : ℕ} (x0 x1 : Basis n) : ‖clawKet x0 x1‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq, sum_append, sum_basis1]
  simp only [clawKet, PiLp.toLp_apply, fst_append, snd_append]
  have h2 : ‖(((Real.sqrt 2 : ℝ) : ℂ))⁻¹‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hF : ∀ c : Basis n, ∑ x : Basis n, ‖(if x = c then (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ else 0)‖ ^ 2
      = 1 / 2 := by
    intro c
    rw [Finset.sum_eq_single c]
    · rw [if_pos rfl, h2]
    · intro x _ hx; rw [if_neg hx]; simp
    · intro h; exact absurd (Finset.mem_univ c) h
  simp only [Bool.false_eq_true, if_false, if_true]
  rw [hF, hF]
  norm_num

lemma norm_ketB {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι) : ‖(ketB b : EuclideanSpace ℂ ι)‖ = 1 := by
  simp [ketB, EuclideanSpace.norm_single]

lemma toBits_get {N : ℕ} (dW : List (Fin N)) (y : Basis N) :
    toBits (fun j : Fin dW.length => y (dW.get j)) = dW.map y := by
  unfold toBits
  rw [show (fun j : Fin dW.length => y (dW.get j)) = y ∘ dW.get from rfl, ← List.map_ofFn,
    List.ofFn_get]

lemma validProj_eq {lam τ n N : ℕ} (X : ClawRand lam τ n) (dW : List (Fin N)) :
    validProj X dW = Matrix.diagonal (fun y : Basis N =>
      if ClawValid X (ofBits (τ * blockLen lam n) (dW.map y)) then (1 : ℂ) else 0) := by
  unfold validProj outcomeProj
  ext y y'
  rw [Matrix.sum_apply]
  by_cases hyy : y = y'
  · subst hyy
    rw [Matrix.diagonal_apply_eq]
    rw [Finset.sum_eq_single (fun j : Fin dW.length => y (dW.get j))]
    · rw [toBits_get]
      by_cases hv : ClawValid X (ofBits (τ * blockLen lam n) (dW.map y))
      · rw [if_pos hv, if_pos hv, Matrix.diagonal_apply_eq, if_pos rfl]
      · rw [if_neg hv, if_neg hv, Matrix.zero_apply]
    · intro o _ ho
      have hne : dW.map y ≠ toBits o := by
        intro h
        apply ho
        rw [← toBits_get] at h
        exact (List.ofFn_injective h).symm
      split_ifs
      · rw [Matrix.diagonal_apply_eq, if_neg hne]
      · rw [Matrix.zero_apply]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Matrix.diagonal_apply_ne _ hyy]
    apply Finset.sum_eq_zero
    intro o _
    split_ifs
    · rw [Matrix.diagonal_apply_ne _ hyy]
    · rw [Matrix.zero_apply]

lemma norm_act_ind {N : ℕ} (P : Basis N → Prop) [DecidablePred P] (w : Ket N) :
    ‖act (Matrix.diagonal (fun y => if P y then (1 : ℂ) else 0)) w‖ ^ 2 =
      ∑ y, (if P y then (1 : ℝ) else 0) * ‖w y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro y _
  simp only [act, PiLp.toLp_apply, Matrix.mulVec_diagonal]
  split_ifs <;> simp

end L32Aux

open L32Aux in
/-- **Lemma 3.2** (p. 13). `Σ_{t ∈ {0,1}^{log T}} E_X ‖|ζ_{X,t}⟩‖² ≤ 1`, for every unitary first stage
`A` of the server (depending on the classical table), every placement of the register `D`
holding `d`, and every pure auxiliary state `|α⟩`. -/
theorem solution (lam τ n w : ℕ) (fk : Basis lam → Basis τ → Basis (n + n))
    (A : Str → Matrix (Basis (msgLen lam τ n + w)) (Basis (msgLen lam τ n + w)) ℂ)
    (hA : ∀ c, A c ∈ Matrix.unitaryGroup (Basis (msgLen lam τ n + w)) ℂ)
    (dW : List (Fin (msgLen lam τ n + w))) (hdW : dW.Nodup)
    (hlen : dW.length = τ * blockLen lam n) (alpha : Ket w) (halpha : ‖alpha‖ = 1) :
    ∑ t : Basis τ, avg (fun X : ClawRand lam τ n => ‖zeta fk A dW alpha X t‖ ^ 2) ≤ 1 := by
  classical
  -- the state before the validity projection
  set wv : ClawRand lam τ n → Basis τ → Ket (msgLen lam τ n + w) := fun X t =>
    act (A (clawTable fk X)) (tensorKet (clawBranch fk X t) alpha) with hwv
  have hwv_rh : ∀ X t z, wv (replaceHidden X t z) t = wv X t := by
    intro X t z
    simp only [hwv]
    have h1 : clawTable fk (replaceHidden X t z) = clawTable fk X := rfl
    have h2 : clawBranch fk (replaceHidden X t z) t = clawBranch fk X t := by
      simp [clawBranch, replaceHidden]
    rw [h1, h2]
  have hnorm : ∀ X t, ‖wv X t‖ ^ 2 = 1 := by
    intro X t
    simp only [hwv]
    rw [L32Aux.norm_act_unitary _ (hA _), L32Aux.norm_tensorKet, halpha]
    unfold clawBranch
    rw [L32Aux.norm_tensorKet, L32Aux.norm_ketB, L32Aux.norm_clawKet]
    norm_num
  have hz : ∀ X t, zeta fk A dW alpha X t = act (validProj X dW) (wv X t) := fun _ _ => rfl
  -- the bound for each `t`
  have hT : (0 : ℝ) < (2 : ℝ) ^ τ := by positivity
  have hbound : ∀ t : Basis τ, avg (fun X : ClawRand lam τ n => ‖zeta fk A dW alpha X t‖ ^ 2) ≤
      ((2 : ℝ) ^ τ)⁻¹ := by
    intro t
    rw [L32Aux.avg_rh t]
    have hX : ∀ X : ClawRand lam τ n, avg (fun z : Fin τ → Basis n =>
        ‖zeta fk A dW alpha (replaceHidden X t z) t‖ ^ 2) ≤ ((2 : ℝ) ^ τ)⁻¹ := by
      intro X
      have hexp : ∀ z, ‖zeta fk A dW alpha (replaceHidden X t z) t‖ ^ 2 =
          ∑ y, (if ClawValid (replaceHidden X t z) (ofBits (τ * blockLen lam n) (dW.map y))
            then (1 : ℝ) else 0) * ‖(wv X t) y‖ ^ 2 := by
        intro z
        rw [hz, hwv_rh, L32Aux.validProj_eq, L32Aux.norm_act_ind]
      simp only [hexp]
      unfold avg
      rw [Finset.mul_sum]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hstep : ∀ y : Basis (msgLen lam τ n + w),
          ∑ z : Fin τ → Basis n, (Fintype.card (Fin τ → Basis n) : ℝ)⁻¹ *
            ((if ClawValid (replaceHidden X t z) (ofBits (τ * blockLen lam n) (dW.map y))
              then (1 : ℝ) else 0) * ‖(wv X t) y‖ ^ 2) ≤ ((2 : ℝ) ^ τ)⁻¹ * ‖(wv X t) y‖ ^ 2 := by
        intro y
        have he := eq_6 lam τ n X t (ofBits (τ * blockLen lam n) (dW.map y))
        unfold avg at he
        have : ∑ z : Fin τ → Basis n, (Fintype.card (Fin τ → Basis n) : ℝ)⁻¹ *
            ((if ClawValid (replaceHidden X t z) (ofBits (τ * blockLen lam n) (dW.map y))
              then (1 : ℝ) else 0) * ‖(wv X t) y‖ ^ 2) =
            ((Fintype.card (Fin τ → Basis n) : ℝ)⁻¹ * ∑ z : Fin τ → Basis n,
              (if ClawValid (replaceHidden X t z) (ofBits (τ * blockLen lam n) (dW.map y))
                then (1 : ℝ) else 0)) * ‖(wv X t) y‖ ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro z _
          ring
        rw [this, he]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        split_ifs <;> simp
      calc ∑ y, ∑ z : Fin τ → Basis n, (Fintype.card (Fin τ → Basis n) : ℝ)⁻¹ *
            ((if ClawValid (replaceHidden X t z) (ofBits (τ * blockLen lam n) (dW.map y))
              then (1 : ℝ) else 0) * ‖(wv X t) y‖ ^ 2)
          ≤ ∑ y, ((2 : ℝ) ^ τ)⁻¹ * ‖(wv X t) y‖ ^ 2 := Finset.sum_le_sum (fun y _ => hstep y)
        _ = ((2 : ℝ) ^ τ)⁻¹ * ‖wv X t‖ ^ 2 := by
          rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
        _ = ((2 : ℝ) ^ τ)⁻¹ := by rw [hnorm, mul_one]
    unfold avg
    have hC : (0 : ℝ) < (Fintype.card (ClawRand lam τ n) : ℝ) := by exact_mod_cast Fintype.card_pos
    calc (Fintype.card (ClawRand lam τ n) : ℝ)⁻¹ * ∑ X : ClawRand lam τ n,
          avg (fun z : Fin τ → Basis n => ‖zeta fk A dW alpha (replaceHidden X t z) t‖ ^ 2)
        ≤ (Fintype.card (ClawRand lam τ n) : ℝ)⁻¹ * ∑ _X : ClawRand lam τ n, ((2 : ℝ) ^ τ)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum (fun X _ => hX X)
      _ = ((2 : ℝ) ^ τ)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
  calc ∑ t : Basis τ, avg (fun X : ClawRand lam τ n => ‖zeta fk A dW alpha X t‖ ^ 2)
      ≤ ∑ _t : Basis τ, ((2 : ℝ) ^ τ)⁻¹ := Finset.sum_le_sum (fun t _ => hbound t)
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have : (Fintype.card (Basis τ) : ℝ) = 2 ^ τ := by
          simp [Fintype.card_fun, Fintype.card_bool]
        rw [this]
        field_simp
