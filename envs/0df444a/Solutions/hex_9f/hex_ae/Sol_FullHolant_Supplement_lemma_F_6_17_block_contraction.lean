-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_17_block_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:33:55.572372+00:00
-- url     : https://prove2.me/submissions/90527a9d-c0f9-44f4-bc91-c8de19fc3e1d

import Mathlib

set_option autoImplicit false

theorem blk_two_0 (r rD s : ℂ) (hs : s ≠ 0) (hrD : rD ≠ 0)
    (P P' Q Q' : Prop) [Decidable P] [Decidable P'] [Decidable Q] [Decidable Q'] :
    ∑ bi : Bool, ∑ bj : Bool,
      (if (bi ^^ bj) = false then (if bi then -s else 1) else 0) *
        (((if P ∧ bi = false then 1 else 0) + r * (if P' ∧ bi = !false then 1 else 0)) *
          ((if Q ∧ bj = false then 1 else 0) + rD * (if Q' ∧ bj = !false then 1 else 0))) =
    (1) * ((if P ∧ (if false then Q' else Q) then 1 else 0) +
      (-s * r * rD) * (if P' ∧ (if false then Q else Q') then 1 else 0)) := by
  simp [Fintype.sum_bool]
  split_ifs <;> first | ring1 | (exfalso; tauto) | (field_simp; done) | (field_simp; ring1)

theorem blk_two_1 (r rD s : ℂ) (hs : s ≠ 0) (hrD : rD ≠ 0)
    (P P' Q Q' : Prop) [Decidable P] [Decidable P'] [Decidable Q] [Decidable Q'] :
    ∑ bi : Bool, ∑ bj : Bool,
      (if (bi ^^ bj) = false then (if bi then -s else 1) else 0) *
        (((if P ∧ bi = false then 1 else 0) + r * (if P' ∧ bi = !false then 1 else 0)) *
          ((if Q ∧ bj = true then 1 else 0) + rD * (if Q' ∧ bj = !true then 1 else 0))) =
    (rD) * ((if P ∧ (if true then Q' else Q) then 1 else 0) +
      (-s * r * rD⁻¹) * (if P' ∧ (if true then Q else Q') then 1 else 0)) := by
  simp [Fintype.sum_bool]
  split_ifs <;> first | ring1 | (exfalso; tauto) | (field_simp; done) | (field_simp; ring1)

theorem blk_two_2 (r rD s : ℂ) (hs : s ≠ 0) (hrD : rD ≠ 0)
    (P P' Q Q' : Prop) [Decidable P] [Decidable P'] [Decidable Q] [Decidable Q'] :
    ∑ bi : Bool, ∑ bj : Bool,
      (if (bi ^^ bj) = false then (if bi then -s else 1) else 0) *
        (((if P ∧ bi = true then 1 else 0) + r * (if P' ∧ bi = !true then 1 else 0)) *
          ((if Q ∧ bj = false then 1 else 0) + rD * (if Q' ∧ bj = !false then 1 else 0))) =
    (-s * rD) * ((if P ∧ (if true then Q' else Q) then 1 else 0) +
      (-(s⁻¹) * r * rD⁻¹) * (if P' ∧ (if true then Q else Q') then 1 else 0)) := by
  simp [Fintype.sum_bool]
  split_ifs <;> first | ring1 | (exfalso; tauto) | (field_simp; done) | (field_simp; ring1)

theorem blk_two_3 (r rD s : ℂ) (hs : s ≠ 0) (hrD : rD ≠ 0)
    (P P' Q Q' : Prop) [Decidable P] [Decidable P'] [Decidable Q] [Decidable Q'] :
    ∑ bi : Bool, ∑ bj : Bool,
      (if (bi ^^ bj) = false then (if bi then -s else 1) else 0) *
        (((if P ∧ bi = true then 1 else 0) + r * (if P' ∧ bi = !true then 1 else 0)) *
          ((if Q ∧ bj = true then 1 else 0) + rD * (if Q' ∧ bj = !true then 1 else 0))) =
    (-s) * ((if P ∧ (if false then Q' else Q) then 1 else 0) +
      (-(s⁻¹) * r * rD) * (if P' ∧ (if false then Q else Q') then 1 else 0)) := by
  simp [Fintype.sum_bool]
  split_ifs <;> first | ring1 | (exfalso; tauto) | (field_simp; done) | (field_simp; ring1)

theorem blk_two_4 (r rD s : ℂ) (hs : s ≠ 0) (hrD : rD ≠ 0)
    (P P' Q Q' : Prop) [Decidable P] [Decidable P'] [Decidable Q] [Decidable Q'] :
    ∑ bi : Bool, ∑ bj : Bool,
      (if (bi ^^ bj) = true then (if bi then -s else 1) else 0) *
        (((if P ∧ bi = false then 1 else 0) + r * (if P' ∧ bi = !false then 1 else 0)) *
          ((if Q ∧ bj = false then 1 else 0) + rD * (if Q' ∧ bj = !false then 1 else 0))) =
    (rD) * ((if P ∧ (if true then Q' else Q) then 1 else 0) +
      (-s * r * rD⁻¹) * (if P' ∧ (if true then Q else Q') then 1 else 0)) := by
  simp [Fintype.sum_bool]
  split_ifs <;> first | ring1 | (exfalso; tauto) | (field_simp; done) | (field_simp; ring1)

theorem blk_two_5 (r rD s : ℂ) (hs : s ≠ 0) (hrD : rD ≠ 0)
    (P P' Q Q' : Prop) [Decidable P] [Decidable P'] [Decidable Q] [Decidable Q'] :
    ∑ bi : Bool, ∑ bj : Bool,
      (if (bi ^^ bj) = true then (if bi then -s else 1) else 0) *
        (((if P ∧ bi = false then 1 else 0) + r * (if P' ∧ bi = !false then 1 else 0)) *
          ((if Q ∧ bj = true then 1 else 0) + rD * (if Q' ∧ bj = !true then 1 else 0))) =
    (1) * ((if P ∧ (if false then Q' else Q) then 1 else 0) +
      (-s * r * rD) * (if P' ∧ (if false then Q else Q') then 1 else 0)) := by
  simp [Fintype.sum_bool]
  split_ifs <;> first | ring1 | (exfalso; tauto) | (field_simp; done) | (field_simp; ring1)

theorem blk_two_6 (r rD s : ℂ) (hs : s ≠ 0) (hrD : rD ≠ 0)
    (P P' Q Q' : Prop) [Decidable P] [Decidable P'] [Decidable Q] [Decidable Q'] :
    ∑ bi : Bool, ∑ bj : Bool,
      (if (bi ^^ bj) = true then (if bi then -s else 1) else 0) *
        (((if P ∧ bi = true then 1 else 0) + r * (if P' ∧ bi = !true then 1 else 0)) *
          ((if Q ∧ bj = false then 1 else 0) + rD * (if Q' ∧ bj = !false then 1 else 0))) =
    (-s) * ((if P ∧ (if false then Q' else Q) then 1 else 0) +
      (-(s⁻¹) * r * rD) * (if P' ∧ (if false then Q else Q') then 1 else 0)) := by
  simp [Fintype.sum_bool]
  split_ifs <;> first | ring1 | (exfalso; tauto) | (field_simp; done) | (field_simp; ring1)

theorem blk_two_7 (r rD s : ℂ) (hs : s ≠ 0) (hrD : rD ≠ 0)
    (P P' Q Q' : Prop) [Decidable P] [Decidable P'] [Decidable Q] [Decidable Q'] :
    ∑ bi : Bool, ∑ bj : Bool,
      (if (bi ^^ bj) = true then (if bi then -s else 1) else 0) *
        (((if P ∧ bi = true then 1 else 0) + r * (if P' ∧ bi = !true then 1 else 0)) *
          ((if Q ∧ bj = true then 1 else 0) + rD * (if Q' ∧ bj = !true then 1 else 0))) =
    (-s * rD) * ((if P ∧ (if true then Q' else Q) then 1 else 0) +
      (-(s⁻¹) * r * rD⁻¹) * (if P' ∧ (if true then Q else Q') then 1 else 0)) := by
  simp [Fintype.sum_bool]
  split_ifs <;> first | ring1 | (exfalso; tauto) | (field_simp; done) | (field_simp; ring1)

theorem blk_same (ai aj : Bool) (r s : ℂ) (hs : s ≠ 0) (P Q : Prop) [Decidable P] [Decidable Q] :
    (∑ bi : Bool, ∑ bj : Bool, (if bi = bj then (if bi then -s else 1) else 0) *
        ((if P ∧ bi = ai ∧ bj = aj then 1 else 0) + r * (if Q ∧ bi = !ai ∧ bj = !aj then 1 else 0)) =
      if ai = aj then
        (if ai then -s else 1) * ((if P then 1 else 0) + (if ai then -r / s else -s * r) * (if Q then 1 else 0))
      else 0) ∧
    (∑ bi : Bool, ∑ bj : Bool, (if bi = bj then 0 else (if bi then -s else 1)) *
        ((if P ∧ bi = ai ∧ bj = aj then 1 else 0) + r * (if Q ∧ bi = !ai ∧ bj = !aj then 1 else 0)) =
      if ai = aj then 0
      else
        (if ai then -s else 1) * ((if P then 1 else 0) + (if ai then -r / s else -s * r) * (if Q then 1 else 0))) := by
  constructor <;> cases ai <;> cases aj <;> simp [Fintype.sum_bool] <;> split_ifs <;>
    first | ring1 | (exfalso; tauto) | (field_simp; done) | (field_simp; ring1)

theorem solution {m n : ℕ} (a : Fin m → Bool) (b : Fin n → Bool) (ai aj : Bool)
    (r rD s : ℂ) (hs : s ≠ 0) (hr : r ≠ 0) (hrD : rD ≠ 0) :
    -- same block, phase kernel K⁺(s) = D(-s)
    (∀ y : Fin m → Bool,
      ∑ bi : Bool, ∑ bj : Bool, (if bi = bj then (if bi then -s else 1) else 0) *
        ((if y = a ∧ bi = ai ∧ bj = aj then 1 else 0) +
          r * (if y = (fun u => !a u) ∧ bi = !ai ∧ bj = !aj then 1 else 0)) =
      if ai = aj then
        (if ai then -s else 1) * ((if y = a then 1 else 0) +
          (if ai then -r / s else -s * r) * (if y = (fun u => !a u) then 1 else 0))
      else 0) ∧
    -- same block, reflection kernel K⁻(s) = D(-s) X
    (∀ y : Fin m → Bool,
      ∑ bi : Bool, ∑ bj : Bool, (if bi = bj then 0 else (if bi then -s else 1)) *
        ((if y = a ∧ bi = ai ∧ bj = aj then 1 else 0) +
          r * (if y = (fun u => !a u) ∧ bi = !ai ∧ bj = !aj then 1 else 0)) =
      if ai = aj then 0
      else
        (if ai then -s else 1) * ((if y = a then 1 else 0) +
          (if ai then -r / s else -s * r) * (if y = (fun u => !a u) then 1 else 0))) ∧
    -- two different blocks, either kernel: one merged block
    (∀ ξ : Bool, ∃ (c ρ : ℂ) (b' : Fin n → Bool), c ≠ 0 ∧
      (b' = b ∨ b' = fun u => !b u) ∧
      (∃ e f : ℤ, (e = 1 ∨ e = -1) ∧ (f = 1 ∨ f = -1) ∧ ρ = -(s ^ e) * r * rD ^ f) ∧
      ∀ (y : Fin m → Bool) (z : Fin n → Bool),
        ∑ bi : Bool, ∑ bj : Bool,
          (if (bi ^^ bj) = ξ then (if bi then -s else 1) else 0) *
            (((if y = a ∧ bi = ai then 1 else 0) +
                r * (if y = (fun u => !a u) ∧ bi = !ai then 1 else 0)) *
              ((if z = b ∧ bj = aj then 1 else 0) +
                rD * (if z = (fun u => !b u) ∧ bj = !aj then 1 else 0))) =
        c * ((if y = a ∧ z = b' then 1 else 0) +
          ρ * (if y = (fun u => !a u) ∧ z = (fun u => !b' u) then 1 else 0))) := by
  classical
  have nb : (fun u => !(fun u => !b u) u) = b := by funext u; simp
  have key2 : ∀ (ξ : Bool), ∃ (c ρ : ℂ) (flip : Bool), c ≠ 0 ∧
      (∃ e f : ℤ, (e = 1 ∨ e = -1) ∧ (f = 1 ∨ f = -1) ∧ ρ = -(s ^ e) * r * rD ^ f) ∧
      ∀ (P P' Q Q' : Prop) [Decidable P] [Decidable P'] [Decidable Q] [Decidable Q'],
        ∑ bi : Bool, ∑ bj : Bool,
          (if (bi ^^ bj) = ξ then (if bi then -s else 1) else 0) *
            (((if P ∧ bi = ai then 1 else 0) + r * (if P' ∧ bi = !ai then 1 else 0)) *
              ((if Q ∧ bj = aj then 1 else 0) + rD * (if Q' ∧ bj = !aj then 1 else 0))) =
        c * ((if P ∧ (if flip then Q' else Q) then 1 else 0) +
          ρ * (if P' ∧ (if flip then Q else Q') then 1 else 0)) := by
    intro ξ
    cases ξ <;> cases ai <;> cases aj
    · exact ⟨1, -s * r * rD, false, by simp [hs, hrD], ⟨1, 1, Or.inl rfl, Or.inl rfl, by simp⟩,
        fun P P' Q Q' _ _ _ _ => blk_two_0 r rD s hs hrD P P' Q Q'⟩
    · exact ⟨rD, -s * r * rD⁻¹, true, by simp [hs, hrD], ⟨1, -1, Or.inl rfl, Or.inr rfl, by simp⟩,
        fun P P' Q Q' _ _ _ _ => blk_two_1 r rD s hs hrD P P' Q Q'⟩
    · exact ⟨-s * rD, -(s⁻¹) * r * rD⁻¹, true, by simp [hs, hrD], ⟨-1, -1, Or.inr rfl, Or.inr rfl, by simp⟩,
        fun P P' Q Q' _ _ _ _ => blk_two_2 r rD s hs hrD P P' Q Q'⟩
    · exact ⟨-s, -(s⁻¹) * r * rD, false, by simp [hs, hrD], ⟨-1, 1, Or.inr rfl, Or.inl rfl, by simp⟩,
        fun P P' Q Q' _ _ _ _ => blk_two_3 r rD s hs hrD P P' Q Q'⟩
    · exact ⟨rD, -s * r * rD⁻¹, true, by simp [hs, hrD], ⟨1, -1, Or.inl rfl, Or.inr rfl, by simp⟩,
        fun P P' Q Q' _ _ _ _ => blk_two_4 r rD s hs hrD P P' Q Q'⟩
    · exact ⟨1, -s * r * rD, false, by simp [hs, hrD], ⟨1, 1, Or.inl rfl, Or.inl rfl, by simp⟩,
        fun P P' Q Q' _ _ _ _ => blk_two_5 r rD s hs hrD P P' Q Q'⟩
    · exact ⟨-s, -(s⁻¹) * r * rD, false, by simp [hs, hrD], ⟨-1, 1, Or.inr rfl, Or.inl rfl, by simp⟩,
        fun P P' Q Q' _ _ _ _ => blk_two_6 r rD s hs hrD P P' Q Q'⟩
    · exact ⟨-s * rD, -(s⁻¹) * r * rD⁻¹, true, by simp [hs, hrD], ⟨-1, -1, Or.inr rfl, Or.inr rfl, by simp⟩,
        fun P P' Q Q' _ _ _ _ => blk_two_7 r rD s hs hrD P P' Q Q'⟩
  refine ⟨fun y => (blk_same ai aj r s hs _ _).1, fun y => (blk_same ai aj r s hs _ _).2, ?_⟩
  intro ξ
  obtain ⟨c, ρ, flip, hc, hρ, h⟩ := key2 ξ
  refine ⟨c, ρ, if flip then (fun u => !b u) else b, hc, ?_, hρ, ?_⟩
  · cases flip
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro y z
    rw [h (y = a) (y = fun u => !a u) (z = b) (z = fun u => !b u)]
    cases flip
    · rfl
    · simp only [if_true, nb]
