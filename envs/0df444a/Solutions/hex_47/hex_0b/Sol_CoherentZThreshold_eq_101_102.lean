-- Prove2me | solution 1 for CoherentZThreshold.eq_101_102
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T12:52:28.942197+00:00
-- url     : https://prove2.me/submissions/9e967072-2eae-4de8-b215-32f091ed8b5d

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

section Aux
open CoherentZThreshold

lemma aux_sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;> simp [sgn, h11, h10]

lemma aux_char_add2 {N : ℕ} (ξ y z : F2Vec N) :
    character ξ (y + z) = character ξ y * character ξ z := by
  unfold character; rw [dotProduct_add, aux_sgn_add]

lemma aux_char_add {N : ℕ} (ξ η y : F2Vec N) :
    character (ξ + η) y = character ξ y * character η y := by
  unfold character; rw [add_dotProduct, aux_sgn_add]

lemma aux_char_comm {N : ℕ} (ξ y : F2Vec N) : character ξ y = character y ξ := by
  unfold character; rw [dotProduct_comm]

lemma aux_char_conj {N : ℕ} (ξ y : F2Vec N) : (starRingEnd ℂ) (character ξ y) = character ξ y := by
  unfold character sgn
  split_ifs <;> simp

lemma aux_add_eq_zero {N : ℕ} (y x : F2Vec N) : y + x = 0 ↔ y = x := by
  constructor
  · intro h0
    funext i
    have := congrFun h0 i
    simp at this
    have h2 : ∀ s t : ZMod 2, s + t = 0 → s = t := by decide
    exact h2 _ _ this
  · intro h0; subst h0; funext i; simp; exact (by decide : ∀ s : ZMod 2, s + s = 0) _

lemma aux_orth {N : ℕ} (a : F2Vec N) :
    ∑ y : F2Vec N, character a y = if a = 0 then (2:ℂ) ^ N else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [character, sgn, dotProduct]
  · rw [if_neg ha]
    obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
      by_contra hc; push Not at hc; exact ha (funext hc)
    have hj1 : a j = 1 := by
      have : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
      exact this _ hj
    have key : ∀ y, character a (y + Pi.single j 1) = - character a y := by
      intro y
      rw [aux_char_add2]
      have : character a (Pi.single j 1) = -1 := by
        unfold character sgn
        rw [dotProduct_single, hj1]; simp
      rw [this]; ring
    have hs : ∑ y : F2Vec N, character a y = ∑ y : F2Vec N, character a (y + Pi.single j 1) :=
      (Fintype.sum_equiv (Equiv.addRight (Pi.single j 1)) _ _ (fun y => rfl)).symm
    simp_rw [key, Finset.sum_neg_distrib] at hs
    have : (2:ℂ) * ∑ y : F2Vec N, character a y = 0 := by linear_combination hs
    simpa using this

lemma aux_parseval {N : ℕ} (f : F2Vec N → ℂ) (hf : ∀ y, ‖f y‖ = 1) :
    ∑ s : F2Vec N, ‖fourier f s‖ ^ 2 = 1 := by
  have h2 : (2:ℂ)^N ≠ 0 := pow_ne_zero _ two_ne_zero
  have step : ∀ s : F2Vec N, fourier f s * (starRingEnd ℂ) (fourier f s)
      = ((2:ℂ)^N)⁻¹ * ((2:ℂ)^N)⁻¹ * ∑ y, ∑ z, f y * (starRingEnd ℂ) (f z) * character (y + z) s := by
    intro s
    simp only [CoherentZThreshold.fourier, map_mul, map_inv₀, map_sum, map_pow, map_ofNat, aux_char_conj]
    rw [mul_mul_mul_comm, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [aux_char_add, aux_char_comm y s, aux_char_comm z s]; ring
  have key : ((∑ s : F2Vec N, ‖fourier f s‖ ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast
    have : ∀ s, ((‖fourier f s‖ : ℂ)) ^ 2 = fourier f s * (starRingEnd ℂ) (fourier f s) := by
      intro s; rw [Complex.mul_conj']
    simp_rw [this, step, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have inner : ∀ y : F2Vec N, ∑ s : F2Vec N, ∑ z : F2Vec N, f y * (starRingEnd ℂ) (f z) * character (y + z) s
        = f y * (starRingEnd ℂ) (f y) * (2:ℂ)^N := by
      intro y
      rw [Finset.sum_comm]
      have : ∀ z : F2Vec N, ∑ s : F2Vec N, f y * (starRingEnd ℂ) (f z) * character (y + z) s
          = f y * (starRingEnd ℂ) (f z) * (if y + z = 0 then (2:ℂ)^N else 0) := by
        intro z; rw [← Finset.mul_sum, aux_orth]
      simp_rw [this, aux_add_eq_zero]
      simp [mul_ite]
    simp_rw [inner]
    have : ∀ y, f y * (starRingEnd ℂ) (f y) = 1 := by
      intro y; rw [Complex.mul_conj', hf y]; simp
    simp_rw [this]
    simp
    field_simp
  exact_mod_cast key

lemma aux_add_self {N : ℕ} (y : F2Vec N) : y + y = 0 := (aux_add_eq_zero y y).2 rfl

lemma aux_fourier_conv {N : ℕ} (f g : F2Vec N → ℂ) (ξ : F2Vec N) :
    CoherentZThreshold.fourier (conv f g) ξ
      = CoherentZThreshold.fourier f ξ * CoherentZThreshold.fourier g ξ := by
  have step : ∀ y : F2Vec N, ∑ x : F2Vec N, character ξ x * g (x + y)
      = character ξ y * ∑ z : F2Vec N, character ξ z * g z := by
    intro y
    rw [← Equiv.sum_comp (Equiv.addRight y), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Equiv.coe_addRight]
    rw [add_assoc, aux_add_self, add_zero, aux_char_add2]; ring
  unfold conv CoherentZThreshold.fourier
  have hx : ∀ x : F2Vec N, character ξ x * (((2:ℂ)^N)⁻¹ * ∑ y : F2Vec N, f y * g (x + y))
      = ∑ y : F2Vec N, ((2:ℂ)^N)⁻¹ * (f y * (character ξ x * g (x + y))) := by
    intro x
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [Finset.sum_congr rfl (fun x _ => hx x), Finset.sum_comm]
  have hy : ∀ y : F2Vec N, ∑ x : F2Vec N, ((2:ℂ)^N)⁻¹ * (f y * (character ξ x * g (x + y)))
      = ((2:ℂ)^N)⁻¹ * (f y * (character ξ y * ∑ z : F2Vec N, character ξ z * g z)) := by
    intro y
    rw [← step y, Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun y _ => hy y), ← Finset.mul_sum]
  have e : ∑ y : F2Vec N, f y * (character ξ y * ∑ z : F2Vec N, character ξ z * g z)
      = (∑ y : F2Vec N, character ξ y * f y) * ∑ z : F2Vec N, character ξ z * g z := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e]; ring

end Aux

theorem solution {n mX mZ k : ℕ} (C : CoherentZThreshold.CSSCode n mX mZ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4) :
    (∀ α : CoherentZThreshold.F2Vec k, ∑ s : CoherentZThreshold.F2Vec mX, ‖CoherentZThreshold.fourier (CoherentZThreshold.fPhase C θ α) s‖ ^ 2 = 1) ∧
    (∀ α β : CoherentZThreshold.F2Vec k, CoherentZThreshold.fourierOneNorm (CoherentZThreshold.gConv C θ α β) ≤ 1) := by
  have hn : ∀ α : CoherentZThreshold.F2Vec k, ∀ y, ‖CoherentZThreshold.fPhase C θ α y‖ = 1 := by
    intro α y
    unfold CoherentZThreshold.fPhase CoherentZThreshold.Utheta
    rw [Matrix.diagonal_apply_eq, norm_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    unfold CoherentZThreshold.sgn
    split_ifs <;> simp [Complex.norm_exp]
  have hP := fun α => aux_parseval _ (hn α)
  refine ⟨hP, fun α β => ?_⟩
  unfold CoherentZThreshold.fourierOneNorm CoherentZThreshold.gConv
  simp_rw [aux_fourier_conv, norm_mul]
  calc ∑ ξ, ‖CoherentZThreshold.fourier (CoherentZThreshold.fPhase C θ α) ξ‖ * ‖CoherentZThreshold.fourier (CoherentZThreshold.fPhase C θ β) ξ‖
      ≤ ∑ ξ, (‖CoherentZThreshold.fourier (CoherentZThreshold.fPhase C θ α) ξ‖ ^ 2 + ‖CoherentZThreshold.fourier (CoherentZThreshold.fPhase C θ β) ξ‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun ξ _ => by nlinarith [sq_nonneg (‖CoherentZThreshold.fourier (CoherentZThreshold.fPhase C θ α) ξ‖ - ‖CoherentZThreshold.fourier (CoherentZThreshold.fPhase C θ β) ξ‖)]
    _ = 1 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, hP α, hP β]; norm_num
