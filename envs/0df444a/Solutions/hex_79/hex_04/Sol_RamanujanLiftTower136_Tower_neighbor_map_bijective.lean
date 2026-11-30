-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.neighbor_map_bijective
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:55:30.45113+00:00
-- url     : https://prove2.me/submissions/55211854-0ae5-453c-b78c-aa898b65ddec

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


theorem goodMat_adj {g : Matrix (Fin 2) (Fin 2) ℚ_[2]} {A B C E : ℤ_[2]} (hg : GoodMat g A B C E) :
    GoodMat g.adjugate E (-B) (-C) A := by
  obtain ⟨g00, g01, g10, g11, hu⟩ := hg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.adjugate_fin_two, g00, g01, g10, g11]
  convert hu using 1; ring

theorem phi_scalar (c : ℤ_[2]) (hc : IsUnit c) (t : ℤ_[2]) :
    phi ((c : ℚ_[2]) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[2])) t = t := by
  have hg : GoodMat ((c : ℚ_[2]) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[2])) c 0 0 c :=
    ⟨by simp, by simp, by simp, by simp, by simpa using hc.mul hc⟩
  have h := phi_spec hg t
  simp only [mul_zero, zero_mul, zero_add, add_zero] at h
  exact hc.mul_left_cancel (by rw [mul_comm] at h; rw [h, mul_comm])

theorem phi_left_inv {g : Matrix (Fin 2) (Fin 2) ℚ_[2]} {A B C E : ℤ_[2]}
    (hg : GoodMat g A B C E) (t : ℤ_[2]) : phi g.adjugate (phi g t) = t := by
  rw [← phi_mul hg (goodMat_adj hg), Matrix.adjugate_mul]
  obtain ⟨g00, g01, g10, g11, hu⟩ := hg
  have hdet : g.det = ((A * E - 2 * B * C : ℤ_[2]) : ℚ_[2]) := by
    rw [Matrix.det_fin_two, g00, g01, g10, g11]; push_cast [coe_two_Zp]; ring
  rw [hdet]
  exact phi_scalar _ hu t

theorem phi_bijective {g : Matrix (Fin 2) (Fin 2) ℚ_[2]} {A B C E : ℤ_[2]}
    (hg : GoodMat g A B C E) : Function.Bijective (phi g) := by
  have hadj := goodMat_adj hg
  refine ⟨Function.LeftInverse.injective (phi_left_inv hg), fun t => ⟨phi g.adjugate t, ?_⟩⟩
  have := phi_left_inv hadj t
  rwa [Matrix.adjugate_adjugate _ (by norm_num), Fintype.card_fin, show (2 - 2 : ℕ) = 0 from rfl, pow_zero, one_smul]
    at this

end RamanujanLiftTower136.Tower.KA136

open RamanujanLiftTower136.Tower in
theorem solution :
    ∀ (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) (A B C E : ℤ_[2]),
      g 0 0 = A → g 0 1 = 2 * B → g 1 0 = C → g 1 1 = E → IsUnit (A * E - 2 * B * C) →
      (g.adjugate 0 0 = E ∧ g.adjugate 0 1 = 2 * (-B) ∧ g.adjugate 1 0 = -C ∧
        g.adjugate 1 1 = A) ∧
      (∀ t : ℤ_[2], phi g.adjugate (phi g t) = t) ∧
      (∀ t : ℤ_[2], phi g (phi g.adjugate t) = t) ∧
      Function.Bijective (phi g) := by
  intro g A B C E g00 g01 g10 g11 gu
  have hg : RamanujanLiftTower136.Tower.GoodMat g A B C E := ⟨g00, g01, g10, g11, gu⟩
  have ha := RamanujanLiftTower136.Tower.KA136.goodMat_adj hg
  refine ⟨⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1⟩,
    RamanujanLiftTower136.Tower.KA136.phi_left_inv hg, fun t => ?_,
    RamanujanLiftTower136.Tower.KA136.phi_bijective hg⟩
  have := RamanujanLiftTower136.Tower.KA136.phi_left_inv ha t
  rwa [Matrix.adjugate_adjugate _ (by norm_num), Fintype.card_fin,
    show (2 - 2 : ℕ) = 0 from rfl, pow_zero, one_smul] at this
