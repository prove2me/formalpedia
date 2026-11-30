-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.neighbor_matrix_action
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:22.023444+00:00
-- url     : https://prove2.me/submissions/631e733b-57ac-4445-ba84-b91357c90096

import Mathlib
import Definitions.hex_00.hex_90.Def_RamanujanLiftTower136_Tower_Graphs
import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra

lemma F_inv_nat (k : ℕ) (hk : k ≠ 0) : ((k : F))⁻¹ = ⟨1/k, 0⟩ := by
  apply inv_eq_of_mul_eq_one_right
  ext <;> simp; field_simp

lemma omega_eq : omega = ⟨1/2, 1/2⟩ := by
  unfold omega r; rw [div_eq_mul_inv]
  have := F_inv_nat 2 (by norm_num); push_cast at this; rw [this]
  ext <;> simp

lemma fc_eq (m : Fin 8 → ℤ) : fromCoordinates m =
   ⟨⟨m 0 + m 1/2 + 5*m 4/4 + 11*m 5/4 - 17*m 7/4, m 1/2 + m 4/4 + 3*m 5/4 - m 6/2 - m 7/4⟩,
    ⟨5*m 2/2 + 11*m 3/2 + m 6/2 + m 7/4, m 2/2 + 3*m 3/2 + m 7/4⟩,
    ⟨5*m 4/4 + 11*m 5/4 + 17*m 7/12, m 4/4 + 3*m 5/4 + m 6/6 + m 7/12⟩,
    ⟨m 6/6 + m 7/12, m 7/12⟩⟩ := by
  have h6 : (1/6 : F) = ⟨1/6, 0⟩ := by
    have := F_inv_nat 6 (by norm_num); push_cast at this; rw [one_div, this]
  have h2 : (1/2 : F) = ⟨1/2, 0⟩ := by
    have := F_inv_nat 2 (by norm_num); push_cast at this; rw [one_div, this]
  simp only [fromCoordinates, Fin.sum_univ_eight, integerBasis, eta, omega_eq, qu, qv, h6, h2,
    scalar, r, qi, qj, qk]
  ext <;> simp <;> ring


end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical Polynomial

lemma selectedRoot_spec {P : ℤ_[2] → Prop} (h : ∃ x, P x) : P (selectedRoot P) := by
  unfold selectedRoot; rw [dif_pos h]; exact h.choose_spec

lemma norm_odd_Zp (k : ℤ) (hk : ¬ (2:ℤ) ∣ k) : ‖(k : ℤ_[2])‖ = 1 := by
  apply le_antisymm (PadicInt.norm_le_one _)
  apply not_lt.1; rw [PadicInt.norm_int_lt_one_iff_dvd]; exact_mod_cast hk

lemma norm_two_Zp : ‖(2 : ℤ_[2])‖ = 1/2 := by
  have := PadicInt.norm_p (p := 2); push_cast at this; rw [this]; norm_num

lemma mem_span_two_of_norm {z : ℤ_[2]} (h : ‖z‖ < 1) : z ∈ Ideal.span {(2 : ℤ_[2])} := by
  rw [Ideal.mem_span_singleton]; have := (PadicInt.norm_lt_one_iff_dvd z).1 h; exact_mod_cast this

lemma alpha_spec : alpha^2 + 3*alpha - 2 = 0 ∧ alpha ∈ Ideal.span {(2 : ℤ_[2])} := by
  unfold alpha
  apply selectedRoot_spec (P := fun x => x^2 + 3*x - 2 = 0 ∧ x ∈ Ideal.span {(2 : ℤ_[2])})
  have h3 : ‖(3 : ℤ_[2])‖ = 1 := by exact_mod_cast norm_odd_Zp 3 (by decide)
  have hn : ‖(X^2 + C 3 * X - C 2 : ℤ_[2][X]).aeval (0:ℤ_[2])‖ <
      ‖(Polynomial.derivative (X^2 + C 3 * X - C 2 : ℤ_[2][X])).aeval (0:ℤ_[2])‖ ^ 2 := by
    simp [h3, norm_two_Zp]; norm_num
  obtain ⟨z, hz, hz2, -⟩ := hensels_lemma hn
  refine ⟨z, ?_, ?_⟩
  · simpa using hz
  · apply mem_span_two_of_norm; simpa [h3] using hz2

lemma zeta_spec : zeta^2 + zeta + 2 = 0 ∧ zeta ∈ Ideal.span {(2 : ℤ_[2])} := by
  unfold zeta
  apply selectedRoot_spec (P := fun x => x^2 + x + 2 = 0 ∧ x ∈ Ideal.span {(2 : ℤ_[2])})
  have hn : ‖(X^2 + X + C 2 : ℤ_[2][X]).aeval (0:ℤ_[2])‖ <
      ‖(Polynomial.derivative (X^2 + X + C 2 : ℤ_[2][X])).aeval (0:ℤ_[2])‖ ^ 2 := by
    simp [norm_two_Zp]; norm_num
  obtain ⟨z, hz, hz2, -⟩ := hensels_lemma hn
  refine ⟨z, ?_, ?_⟩
  · simpa using hz
  · apply mem_span_two_of_norm; simpa using hz2

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical

/-- Matrices with integral entries, even upper-right entry and unit determinant. -/
def GoodMat (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) (A B C E : ℤ_[2]) : Prop :=
  g 0 0 = A ∧ g 0 1 = 2*B ∧ g 1 0 = C ∧ g 1 1 = E ∧ IsUnit (A*E - 2*B*C)

lemma two_nonunit : ¬ IsUnit (2 : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]
  have := PadicInt.norm_p (p := 2); push_cast at this; rw [this]; norm_num

lemma isUnit_of_sub_two_mul {x y : ℤ_[2]} (h : IsUnit (x - 2*y)) : IsUnit x := by
  by_contra hx
  have h1 : x ∈ IsLocalRing.maximalIdeal ℤ_[2] := hx
  have h2 : 2*y ∈ IsLocalRing.maximalIdeal ℤ_[2] :=
    Ideal.mul_mem_right _ _ (show (2:ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] from two_nonunit)
  exact (IsLocalRing.maximalIdeal ℤ_[2]).ne_top_iff_one.1 (Ideal.IsMaximal.ne_top inferInstance)
    (by have := Ideal.sub_mem _ h1 h2; exact (IsLocalRing.mem_maximalIdeal _).1 this h |>.elim)

lemma GoodMat.unitE {g A B C E} (h : GoodMat g A B C E) : IsUnit E := by
  have := isUnit_of_sub_two_mul (y := B*C) (by rw [← mul_assoc]; exact h.2.2.2.2)
  exact isUnit_of_mul_isUnit_right this

lemma GoodMat.unitA {g A B C E} (h : GoodMat g A B C E) : IsUnit A := by
  have := isUnit_of_sub_two_mul (y := B*C) (by rw [← mul_assoc]; exact h.2.2.2.2)
  exact isUnit_of_mul_isUnit_left this

lemma den_unit {C E : ℤ_[2]} (hE : IsUnit E) (t : ℤ_[2]) : IsUnit (2*C*t + E) := by
  have : IsUnit (2*C*t + E - 2*(C*t)) := by ring_nf; exact hE
  apply isUnit_of_sub_two_mul this

lemma coe_two_Zp : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by
  have := PadicInt.coe_natCast (p := 2) 2; exact_mod_cast this

lemma toPadicInt_of_norm (y : ℚ_[2]) (h : ‖y‖ ≤ 1) : ((toPadicInt y : ℤ_[2]) : ℚ_[2]) = y := by
  unfold toPadicInt; erw [dif_pos h]

lemma toPadicInt_coe (x : ℤ_[2]) : toPadicInt (x : ℚ_[2]) = x :=
  PadicInt.ext (toPadicInt_of_norm _ x.2)

/-- The fractional-linear value in `ℤ_[2]`. -/
lemma phi_spec {g A B C E} (h : GoodMat g A B C E) (t : ℤ_[2]) :
    phi g t * (2*C*t + E) = A*t + B := by
  obtain ⟨u, hu⟩ := den_unit h.unitE (C := C) t
  have key : ((g 0 0 * (t : ℚ_[2]) + g 0 1 / 2) / (2*g 1 0*(t : ℚ_[2]) + g 1 1)) =
      (((A*t + B) * (u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) := by
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1]
    have hu' : ((2*C*t+E : ℤ_[2]) : ℚ_[2]) = ((u : ℤ_[2]) : ℚ_[2]) := by rw [hu]
    have hne : ((u : ℤ_[2]) : ℚ_[2]) ≠ 0 := by
      intro h0; exact u.ne_zero (PadicInt.ext h0)
    have hinv : (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) = ((u : ℤ_[2]) : ℚ_[2])⁻¹ := by
      have h1 : ((u : ℤ_[2]) : ℚ_[2]) * (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) = 1 := by
        rw [← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one]
      exact eq_inv_of_mul_eq_one_right h1
    push_cast [coe_two_Zp] at hu' ⊢
    rw [hinv, ← hu']
    field_simp
  unfold phi; rw [key, toPadicInt_coe, ← hu, mul_assoc, Units.inv_mul, mul_one]

lemma phi_sub {g A B C E} (h : GoodMat g A B C E) (t u : ℤ_[2]) :
    (phi g t - phi g u) * ((2*C*t + E) * (2*C*u + E)) = (A*E - 2*B*C) * (t - u) := by
  have h1 := phi_spec h t; have h2 := phi_spec h u
  linear_combination (2*C*u+E) * h1 - (2*C*t+E) * h2

lemma valuation_unit {u : ℤ_[2]} (hu : IsUnit u) : u.valuation = 0 := by
  obtain ⟨v, rfl⟩ := hu
  have h := PadicInt.valuation_mul (x := (v : ℤ_[2])) (y := ((v⁻¹ : ℤ_[2]ˣ) : ℤ_[2]))
    v.ne_zero (v⁻¹).ne_zero
  rw [Units.mul_inv, PadicInt.valuation_one] at h; omega

lemma phi_isometry {g A B C E} (h : GoodMat g A B C E) (t u : ℤ_[2]) (htu : t ≠ u) :
    phi g t ≠ phi g u ∧ (phi g t - phi g u).valuation = (t - u).valuation := by
  have hs := phi_sub h t u
  have hd : IsUnit ((2*C*t + E) * (2*C*u + E)) := (den_unit h.unitE t).mul (den_unit h.unitE u)
  have hdet := h.2.2.2.2
  have htu' : t - u ≠ 0 := sub_ne_zero.2 htu
  have hne : phi g t - phi g u ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hs
    exact (mul_ne_zero hdet.ne_zero htu') hs.symm
  refine ⟨sub_ne_zero.1 hne, ?_⟩
  have := congrArg PadicInt.valuation hs
  rw [PadicInt.valuation_mul hne hd.ne_zero, PadicInt.valuation_mul hdet.ne_zero htu',
    valuation_unit hd, valuation_unit hdet] at this
  omega

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower.KA136
open RamanujanLiftTower136.Tower

theorem translation (t : ℤ_[2]) :
    phi !![1, 2 * (t : ℚ_[2]); 0, 1] 0 = t := by
  unfold phi
  simp
  exact toPadicInt_coe t

theorem goodMat_mul {g h : Matrix (Fin 2) (Fin 2) ℚ_[2]} {A B C E A' B' C' E' : ℤ_[2]}
    (hg : GoodMat g A B C E) (hh : GoodMat h A' B' C' E') :
    GoodMat (h * g) (A' * A + 2 * B' * C) (A' * B + B' * E) (C' * A + E' * C)
      (2 * C' * B + E' * E) := by
  obtain ⟨g00, g01, g10, g11, hgu⟩ := hg
  obtain ⟨h00, h01, h10, h11, hhu⟩ := hh
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two, g00, g10, h00, h01]; push_cast [coe_two_Zp]; ring
  · rw [Matrix.mul_apply, Fin.sum_univ_two, g01, g11, h00, h01]; push_cast [coe_two_Zp]; ring
  · rw [Matrix.mul_apply, Fin.sum_univ_two, g00, g10, h10, h11]; push_cast; ring
  · rw [Matrix.mul_apply, Fin.sum_univ_two, g01, g11, h10, h11]; push_cast [coe_two_Zp]; ring
  · have := hhu.mul hgu
    convert this using 1; ring

theorem phi_mul {g h : Matrix (Fin 2) (Fin 2) ℚ_[2]} {A B C E A' B' C' E' : ℤ_[2]}
    (hg : GoodMat g A B C E) (hh : GoodMat h A' B' C' E') (t : ℤ_[2]) :
    phi (h * g) t = phi h (phi g t) := by
  have hgh := goodMat_mul hg hh
  have h1 := phi_spec hg t
  have h2 := phi_spec hh (phi g t)
  have h3 := phi_spec hgh t
  have hD := den_unit hgh.unitE (C := C' * A + E' * C) t
  apply hD.mul_right_cancel
  rw [h3]
  linear_combination (-(2 * C * t + E)) * h2 - (A' - 2 * C' * phi h (phi g t)) * h1

theorem stabilizer {g : Matrix (Fin 2) (Fin 2) ℚ_[2]} {A B C E : ℤ_[2]}
    (hg : GoodMat g A B C E) (n : ℕ) :
    (2 : ℤ_[2]) ^ n ∣ phi g 0 ↔ (2 : ℤ_[2]) ^ n ∣ B := by
  have h := phi_spec hg 0
  simp only [mul_zero, zero_add] at h
  obtain ⟨u, hu⟩ := hg.unitE
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k * E, by rw [← h, hk]; ring⟩
  · rintro ⟨k, hk⟩
    refine ⟨k * ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]), ?_⟩
    have : phi g 0 = B * ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) := by
      rw [← h, ← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [this, hk]; ring

end RamanujanLiftTower136.Tower.KA136

namespace RamanujanLiftTower136.Tower.SV136
open RamanujanLiftTower136.Tower

theorem phi_smul (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) (l : ℚ_[2]) (hl : l ≠ 0) (t : ℤ_[2]) :
    phi (l • g) t = phi g t := by
  unfold phi
  congr 1
  simp only [Matrix.smul_apply, smul_eq_mul]
  have e1 : l * g 0 0 * (t : ℚ_[2]) + l * g 0 1 / 2 = l * (g 0 0 * (t : ℚ_[2]) + g 0 1 / 2) := by ring
  have e2 : 2 * (l * g 1 0) * (t : ℚ_[2]) + l * g 1 1 = l * (2 * g 1 0 * (t : ℚ_[2]) + g 1 1) := by ring
  rw [e1, e2, mul_div_mul_left _ _ hl]

theorem matrix_column {g : Matrix (Fin 2) (Fin 2) ℚ_[2]} {A B C E : ℤ_[2]}
    (h : GoodMat g A B C E) (t : ℤ_[2]) :
    g.mulVec ![2 * (t : ℚ_[2]), 1] =
      ((2 * C * t + E : ℤ_[2]) : ℚ_[2]) • ![2 * ((phi g t : ℤ_[2]) : ℚ_[2]), 1] := by
  have hs := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) (phi_spec h t)
  push_cast [coe_two_Zp] at hs
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h.1, h.2.1, coe_two_Zp]
    linear_combination (-2 : ℚ_[2]) * hs
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h.2.2.1, h.2.2.2.1, coe_two_Zp]
    ring

end RamanujanLiftTower136.Tower.SV136

open RamanujanLiftTower136.Tower in
theorem solution :
    (∀ (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) (l : ℚ_[2]), l ≠ 0 → ∀ t : ℤ_[2], phi (l • g) t = phi g t) ∧
    (∀ (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) (A B C E : ℤ_[2]),
      g 0 0 = A → g 0 1 = 2 * B → g 1 0 = C → g 1 1 = E → IsUnit (A * E - 2 * B * C) →
      ∀ t : ℤ_[2], IsUnit (2 * C * t + E) ∧
        g.mulVec ![2 * (t : ℚ_[2]), 1] =
          ((2 * C * t + E : ℤ_[2]) : ℚ_[2]) • ![2 * ((phi g t : ℤ_[2]) : ℚ_[2]), 1]) := by
  refine ⟨RamanujanLiftTower136.Tower.SV136.phi_smul, ?_⟩
  intro g A B C E h00 h01 h10 h11 hu t
  have hg : RamanujanLiftTower136.Tower.GoodMat g A B C E := ⟨h00, h01, h10, h11, hu⟩
  exact ⟨RamanujanLiftTower136.Tower.den_unit hg.unitE t,
    RamanujanLiftTower136.Tower.SV136.matrix_column hg t⟩
