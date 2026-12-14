-- Prove2me | solution 1 for DCPSim.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:53:54.943052+00:00
-- url     : https://prove2.me/submissions/346e1feb-abbc-4fb7-8305-b84f35c25e82

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

open DCPSim

namespace P2M_8e96ddf6

variable {n : ℕ}

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

lemma neg_one_pow_add' (x y : ZMod 2) :
    ((-1 : ℂ)) ^ (x + y).val = (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ y.val := by
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

lemma neg_one_pow_mul_self (k : ℕ) : ((-1 : ℂ)) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← mul_pow]; norm_num

lemma dot_add_left (u v x : Bits n) : dot (u + v) x = dot u x + dot v x := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_add_right (u x y : Bits n) : dot u (x + y) = dot u x + dot u y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_zero_left (x : Bits n) : dot 0 x = 0 := by simp [dot]

lemma dot_single (i : Fin n) (t : ZMod 2) (w : Bits n) : dot (Pi.single i t) w = t * w i := by
  simp [dot, Pi.single_apply]

lemma add_self_bits (a : Bits n) : a + a = 0 := by
  ext i
  simp only [Pi.add_apply, Pi.zero_apply]
  rcases zmod2_cases (a i) with h | h <;> rw [h] <;> decide

lemma Xs_zero : (Xs (0 : Bits n)) = 1 := by
  ext y x; simp [Xs, Matrix.one_apply]

lemma Xs_mul_diagonal (a : Bits n) (d : Bits n → ℂ) :
    Xs a * Matrix.diagonal d = Matrix.diagonal (fun w => d (w + a)) * Xs a := by
  ext y x
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Xs, Matrix.of_apply]
  split_ifs with h
  · subst h; simp [add_assoc, add_self_bits]
  · simp

lemma Xs_mul_Xs (a b : Bits n) : Xs a * Xs b = Xs (a + b) := by
  ext y x
  simp only [Xs, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  rw [add_assoc, add_comm b a]

/-- Monomial matrices `diag(d) X(a)` whose phase function has "affine-character" increments. -/
def Qd (d : Bits n → ℂ) : Prop :=
  ∀ b : Bits n, ∃ (c : ℂ) (z : Bits n), ∀ w, d (w + b) = c * (-1 : ℂ) ^ (dot z w).val * d w

def PP (g : Mat n) : Prop :=
  ∃ (a : Bits n) (d : Bits n → ℂ), (∀ w, d w ≠ 0) ∧ g = Matrix.diagonal d * Xs a ∧ Qd d

lemma diag_X_mul (d₁ d₂ : Bits n → ℂ) (a₁ a₂ : Bits n) :
    Matrix.diagonal d₁ * Xs a₁ * (Matrix.diagonal d₂ * Xs a₂) =
      Matrix.diagonal (fun w => d₁ w * d₂ (w + a₁)) * Xs (a₁ + a₂) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Xs a₁), Xs_mul_diagonal, Matrix.mul_assoc,
    Xs_mul_Xs, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]

lemma PP_mul {g h : Mat n} (hg : PP g) (hh : PP h) : PP (g * h) := by
  obtain ⟨a₁, d₁, hd₁, rfl, q₁⟩ := hg
  obtain ⟨a₂, d₂, hd₂, rfl, q₂⟩ := hh
  refine ⟨a₁ + a₂, fun w => d₁ w * d₂ (w + a₁), fun w => mul_ne_zero (hd₁ w) (hd₂ _),
    diag_X_mul _ _ _ _, ?_⟩
  intro b
  obtain ⟨c₁, z₁, h₁⟩ := q₁ b
  obtain ⟨c₂, z₂, h₂⟩ := q₂ b
  refine ⟨c₁ * c₂ * (-1 : ℂ) ^ (dot z₂ a₁).val, z₁ + z₂, fun w => ?_⟩
  have e : w + b + a₁ = (w + a₁) + b := add_right_comm _ _ _
  simp only
  rw [e, h₁, h₂, dot_add_left, dot_add_right, neg_one_pow_add', neg_one_pow_add']
  ring

lemma PP_one : PP (1 : Mat n) := by
  refine ⟨0, fun _ => 1, fun _ => one_ne_zero, ?_, ?_⟩
  · rw [Xs_zero, Matrix.mul_one, Matrix.diagonal_one]
  · intro b
    exact ⟨1, 0, fun w => by simp [dot_zero_left]⟩

lemma PP_inv (u : (Mat n)ˣ) (hu : PP (u : Mat n)) : PP ((u⁻¹ : (Mat n)ˣ) : Mat n) := by
  obtain ⟨a, d, hd, hud, q⟩ := hu
  refine ⟨a, fun w => (d (w + a))⁻¹, fun w => inv_ne_zero (hd _), ?_, ?_⟩
  · have hB : Matrix.diagonal (fun w => (d (w + a))⁻¹) * Xs a * (u : Mat n) = 1 := by
      rw [hud, diag_X_mul, add_self_bits, Xs_zero, Matrix.mul_one]
      have : (fun w => (d (w + a))⁻¹ * d (w + a)) = fun _ => (1 : ℂ) := by
        funext w; exact inv_mul_cancel₀ (hd _)
      rw [this, Matrix.diagonal_one]
    calc ((u⁻¹ : (Mat n)ˣ) : Mat n)
        = (Matrix.diagonal (fun w => (d (w + a))⁻¹) * Xs a * (u : Mat n)) *
            ((u⁻¹ : (Mat n)ˣ) : Mat n) := by rw [hB, Matrix.one_mul]
      _ = Matrix.diagonal (fun w => (d (w + a))⁻¹) * Xs a := by
            rw [Matrix.mul_assoc _ (u : Mat n), Units.mul_inv, Matrix.mul_one]
  · intro b
    obtain ⟨c, z, hq⟩ := q b
    refine ⟨c⁻¹ * (-1 : ℂ) ^ (dot z a).val, z, fun w => ?_⟩
    have e : w + b + a = (w + a) + b := add_right_comm _ _ _
    simp only
    rw [e, hq, dot_add_right, neg_one_pow_add']
    have h1 : ((-1 : ℂ) ^ (dot z w).val)⁻¹ = (-1 : ℂ) ^ (dot z w).val :=
      inv_eq_of_mul_eq_one_right (neg_one_pow_mul_self _)
    have h2 : ((-1 : ℂ) ^ (dot z a).val)⁻¹ = (-1 : ℂ) ^ (dot z a).val :=
      inv_eq_of_mul_eq_one_right (neg_one_pow_mul_self _)
    simp only [mul_inv, h1, h2]
    ring

lemma val0 : (0 : ZMod 2).val = 0 := rfl
lemma val1 : (1 : ZMod 2).val = 1 := rfl
lemma one_add_one_z2 : (1 + 1 : ZMod 2) = 0 := by decide

def KK (n : ℕ) : Subgroup (Mat n)ˣ where
  carrier := {u | PP (u : Mat n)}
  mul_mem' := fun {a b} ha hb => by
    show PP ((a * b : (Mat n)ˣ) : Mat n)
    rw [Units.val_mul]; exact PP_mul ha hb
  one_mem' := by show PP ((1 : (Mat n)ˣ) : Mat n); rw [Units.val_one]; exact PP_one
  inv_mem' := fun {u} hu => PP_inv u hu

lemma PP_diag (d : Bits n → ℂ) (hd : ∀ w, d w ≠ 0) (q : Qd d) : PP (Matrix.diagonal d) :=
  ⟨0, d, hd, by rw [Xs_zero, Matrix.mul_one], q⟩

lemma PP_gen (U : Mat n) (hU : U ∈ dcpGens n) : PP U := by
  rcases hU with h | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, j, hij, h⟩
  · -- ω8 • 1
    subst h
    have hω : ω8 ≠ 0 := Complex.exp_ne_zero _
    have : ω8 • (1 : Mat n) = Matrix.diagonal (fun _ => ω8) := by
      ext y x; simp [Matrix.one_apply, Matrix.diagonal_apply]
    rw [this]
    refine PP_diag _ (fun _ => hω) ?_
    intro b; exact ⟨1, 0, fun w => by simp [dot_zero_left]⟩
  · -- X
    subst h
    refine ⟨eb i, fun _ => 1, fun _ => one_ne_zero, ?_, ?_⟩
    · rw [Matrix.diagonal_one, Matrix.one_mul]; rfl
    · intro b; exact ⟨1, 0, fun w => by simp [dot_zero_left]⟩
  · -- S
    subst h
    refine PP_diag _ (fun w => by split_ifs <;> simp [Complex.I_ne_zero]) ?_
    intro b
    refine ⟨if b i = 1 then Complex.I else 1, Pi.single i (b i), fun w => ?_⟩
    rw [dot_single]
    simp only [Pi.add_apply]
    rcases zmod2_cases (w i) with h1 | h1 <;> rcases zmod2_cases (b i) with h2 | h2 <;>
      simp [h1, h2, val1, one_add_one_z2]
  · -- CZ
    subst h
    refine PP_diag _ (fun w => by split_ifs <;> norm_num) ?_
    intro b
    refine ⟨if b i = 1 ∧ b j = 1 then -1 else 1, Pi.single i (b j) + Pi.single j (b i),
      fun w => ?_⟩
    rw [dot_add_left, dot_single, dot_single]
    simp only [Pi.add_apply]
    rcases zmod2_cases (w i) with h1 | h1 <;> rcases zmod2_cases (w j) with h2 | h2 <;>
      rcases zmod2_cases (b i) with h3 | h3 <;> rcases zmod2_cases (b j) with h4 | h4 <;>
      simp [h1, h2, h3, h4, val1, one_add_one_z2]

lemma DCP_le_KK : DCPGroup n ≤ KK n := by
  apply (Subgroup.closure_le _).mpr
  intro u hu
  exact PP_gen (u : Mat n) hu

lemma comm_form (g h : (Mat n)ˣ) (hg : g ∈ DCPGroup n) (hh : h ∈ DCPGroup n) :
    ∃ (c : ℂ) (z : Bits n), ((g * h * g⁻¹ * h⁻¹ : (Mat n)ˣ) : Mat n) = c • Zs z := by
  obtain ⟨a, d, hd, hgd, qd⟩ := DCP_le_KK hg
  obtain ⟨b, e, he, hhe, qe⟩ := DCP_le_KK hh
  obtain ⟨c₁, z₁, h₁⟩ := qd b
  obtain ⟨c₂, z₂, h₂⟩ := qe a
  have hc₁ : c₁ ≠ 0 := by
    intro hc; have := h₁ 0; rw [hc] at this; simp at this; exact hd _ this
  refine ⟨c₂ / c₁, z₁ + z₂, ?_⟩
  have key : (c₂ / c₁) • Zs (z₁ + z₂) * ((h : Mat n) * (g : Mat n)) =
      (g : Mat n) * (h : Mat n) := by
    rw [hgd, hhe, diag_X_mul, diag_X_mul, Zs, ← Matrix.diagonal_smul, ← Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal, add_comm b a]
    congr 2
    funext w
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h₁, h₂, dot_add_left, neg_one_pow_add']
    have hs := neg_one_pow_mul_self (dot z₁ w).val
    have hcc : c₂ / c₁ * c₁ = c₂ := div_mul_cancel₀ _ hc₁
    generalize (-1 : ℂ) ^ (dot z₁ w).val = s₁ at hs ⊢
    generalize (-1 : ℂ) ^ (dot z₂ w).val = s₂
    linear_combination (s₁ * s₁ * s₂ * e w * d w) * hcc + (c₂ * s₂ * e w * d w) * hs
  have e1 : g * h * g⁻¹ * h⁻¹ * (h * g) = g * h := by group
  calc ((g * h * g⁻¹ * h⁻¹ : (Mat n)ˣ) : Mat n)
      = ((g * h * g⁻¹ * h⁻¹ * (h * g) : (Mat n)ˣ) : Mat n) *
          (((h * g)⁻¹ : (Mat n)ˣ) : Mat n) := by
        rw [Units.val_mul _ (h * g), Units.mul_inv_cancel_right]
    _ = ((g * h : (Mat n)ˣ) : Mat n) * (((h * g)⁻¹ : (Mat n)ˣ) : Mat n) := by rw [e1]
    _ = (c₂ / c₁) • Zs (z₁ + z₂) := by
        rw [Units.val_mul g h, ← key, ← Units.val_mul h g, Units.mul_inv_cancel_right]

end P2M_8e96ddf6

open P2M_8e96ddf6 in
theorem solution {n : ℕ} (ψ : Bits n → ℂ) (hψ : ψ ≠ 0) (g h : (Mat n)ˣ)
    (hg : g ∈ Dstab ψ) (hh : h ∈ Dstab ψ) :
    ∃ (ε : ℂ) (z : Bits n), (ε = 1 ∨ ε = -1) ∧
      ((g * h * g⁻¹ * h⁻¹ : (Mat n)ˣ) : Mat n) = ε • Zs z ∧ g * h * g⁻¹ * h⁻¹ ∈ Dstab ψ := by
  have hmem : g * h * g⁻¹ * h⁻¹ ∈ Dstab ψ :=
    (Dstab ψ).mul_mem ((Dstab ψ).mul_mem ((Dstab ψ).mul_mem hg hh) ((Dstab ψ).inv_mem hg))
      ((Dstab ψ).inv_mem hh)
  obtain ⟨c, z, hcz⟩ := comm_form g h (Subgroup.mem_inf.mp hg).1 (Subgroup.mem_inf.mp hh).1
  refine ⟨c, z, ?_, hcz, hmem⟩
  have hfix : ((g * h * g⁻¹ * h⁻¹ : (Mat n)ˣ) : Mat n).mulVec ψ = ψ :=
    (Subgroup.mem_inf.mp hmem).2 ψ rfl
  rw [hcz] at hfix
  obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hψ (funext hcon)
  have hx2 := congrFun hfix x
  rw [Matrix.smul_mulVec, Zs, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul] at hx2
  rcases neg_one_pow_eq_or ℂ (dot z x).val with h1 | h1 <;> rw [h1] at hx2
  · left
    apply mul_right_cancel₀ hx
    linear_combination hx2
  · right
    apply mul_right_cancel₀ hx
    linear_combination (-1 : ℂ) * hx2
