-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.ideal_norm_principal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:28:55.858924+00:00
-- url     : https://prove2.me/submissions/c51713a5-eeec-4b9e-96b2-800c6efbbda9

import Definitions.hex_b8.hex_bb.Def_RLT136_LibE

namespace RamanujanLiftTower136.Tower.NM136
open RamanujanLiftTower136.Tower

theorem ker_redP (p : ℕ) (hp : admissible p) : RingHom.ker (redP p hp) = P p :=
  le_antisymm (fun x hx => mem_P_of p hp x hx) (P_le_ker p hp)

theorem redP_surj (p : ℕ) (hp : admissible p) : Function.Surjective (redP p hp) := by
  intro x
  haveI : NeZero p := ⟨hp.1.ne_zero⟩
  refine ⟨(x.val : OF), ?_⟩
  rw [map_natCast]; exact ZMod.natCast_zmod_val x

noncomputable def residueEquivP (p : ℕ) (hp : admissible p) : OF ⧸ P p ≃+* ZMod p :=
  (Ideal.quotEquivOfEq (ker_redP p hp).symm).trans
    (RingHom.quotientKerEquivOfSurjective (redP_surj p hp))


theorem absNorm_span (z : OF) :
    ((Ideal.absNorm (Ideal.span {z}) : ℕ) : ℚ) = |QuadraticAlgebra.norm (z : F)| := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, Algebra.coe_norm_int,
    Algebra.norm_apply, ← QuadraticAlgebra.det_toLinearMap_eq_norm]
  rfl

theorem absNorm_coords (z : OF) (a b : ℤ) (h : (z : F) = a + b * omega) :
    Ideal.absNorm (Ideal.span {z}) = (a ^ 2 + a * b - 4 * b ^ 2).natAbs := by
  have hz : (z : F) = ⟨a + b / 2, b / 2⟩ := by
    rw [h, omega_eq']; ext <;> simp <;> ring
  have hc := coords_eq z a b hz
  have h1 := absNorm_span z
  rw [norm_coords, hc.1, hc.2] at h1
  have h2 : (((a ^ 2 + a * b - 4 * b ^ 2).natAbs : ℕ) : ℚ) = |((a : ℚ) ^ 2 + a * b - 4 * b ^ 2)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; ring_nf
  exact_mod_cast h1.trans h2.symm

theorem absNorm_Q : Ideal.absNorm Q = 2 := by
  rw [Q_eq_span]
  have h1 := absNorm_span etaQ
  have hc := coords_eq etaQ 2 (-1) (by rw [coe_etaQ]; ext <;> norm_num)
  rw [norm_coords, hc.1, hc.2] at h1
  have h2 : ((Ideal.absNorm (Ideal.span {etaQ}) : ℕ) : ℚ) = 2 := by rw [h1]; norm_num
  exact_mod_cast h2

theorem absNorm_P (p : ℕ) (hp : admissible p) : Ideal.absNorm (P p) = p := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr (residueEquivP p hp).toEquiv,
    Nat.card_zmod]

end RamanujanLiftTower136.Tower.NM136

open RamanujanLiftTower136.Tower in
theorem solution :
    (∀ z : OF, ((Ideal.absNorm (Ideal.span {z}) : ℕ) : ℚ) = |QuadraticAlgebra.norm (z : F)|) ∧
    (∀ (z : OF) (a b : ℤ), (z : F) = a + b * omega →
      Ideal.absNorm (Ideal.span {z}) = (a ^ 2 + a * b - 4 * b ^ 2).natAbs) ∧
    Ideal.absNorm Q = 2 ∧
    (∀ p : ℕ, admissible p → Ideal.absNorm (P p) = p) :=
  ⟨RamanujanLiftTower136.Tower.NM136.absNorm_span, RamanujanLiftTower136.Tower.NM136.absNorm_coords,
    RamanujanLiftTower136.Tower.NM136.absNorm_Q, RamanujanLiftTower136.Tower.NM136.absNorm_P⟩
