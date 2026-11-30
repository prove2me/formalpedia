-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.dyadic_splitting_ideals
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:14:48.485163+00:00
-- url     : https://prove2.me/submissions/5bc2f0d3-666d-48d7-95fe-468da1b13776

import Definitions.hex_cc.hex_41.Def_RLT136_LibA

namespace RamanujanLiftTower136.Tower.DQ136
open RamanujanLiftTower136.Tower

lemma omegaO_sq : omegaO * omegaO = omegaO + 4 := by
  apply NumberField.RingOfIntegers.coe_injective
  show (omegaO : F) * (omegaO : F) = (omegaO : F) + ((4 : OF) : F)
  rw [coe_omegaO, show ((4 : OF) : F) = 4 by push_cast; rfl]
  ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] <;> norm_num

lemma unit_a : IsUnit (2 * omegaO + 3) :=
  IsUnit.of_mul_eq_one (2 * omegaO - 5) (by linear_combination (4 : OF) * omegaO_sq)

lemma unit_b : IsUnit (2 * omegaO - 5) :=
  IsUnit.of_mul_eq_one (2 * omegaO + 3) (by linear_combination (4 : OF) * omegaO_sq)

lemma set_eq (c : F) (d : OF) (hd : (d : F) = c) (e : F) (f : OF) (hf : (f : F) = e) :
    {x : OF | algebraMap OF F x = c ∨ algebraMap OF F x = e} = {d, f} := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h)
    · left; exact NumberField.RingOfIntegers.coe_injective (h.trans hd.symm)
    · right; exact NumberField.RingOfIntegers.coe_injective (h.trans hf.symm)
  · rintro (rfl | rfl)
    · left; exact hd
    · right; exact hf

def Qp : Ideal OF := Ideal.span {x | algebraMap OF F x = 2 ∨ algebraMap OF F x = omega - 1}

lemma coe_two : ((2 : OF) : F) = 2 := by push_cast; rfl

lemma Qp_eq : Qp = Ideal.span {1 + omegaO} := by
  have hs : {x : OF | algebraMap OF F x = 2 ∨ algebraMap OF F x = omega - 1} = {2, omegaO - 1} :=
    set_eq 2 2 coe_two (omega - 1) (omegaO - 1)
      (by rw [show ((omegaO - 1 : OF) : F) = (omegaO : F) - 1 by push_cast; rfl, coe_omegaO,
        omega_eq'])
  unfold Qp; rw [hs]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.mem_span_singleton'.2 ⟨omegaO - 2, by linear_combination omegaO_sq⟩
    · exact Ideal.mem_span_singleton'.2 ⟨3 - omegaO, by linear_combination -omegaO_sq⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have h1 : (2 : OF) ∈ Ideal.span ({2, omegaO - 1} : Set OF) := Ideal.subset_span (by simp)
    have h2 : omegaO - 1 ∈ Ideal.span ({2, omegaO - 1} : Set OF) := Ideal.subset_span (by simp)
    have := Ideal.add_mem _ h1 h2
    rwa [show (2 : OF) + (omegaO - 1) = 1 + omegaO by ring] at this

theorem Q_eta : Q = Ideal.span {omegaO + 2} := by
  rw [Q_eq_span, Ideal.span_singleton_eq_span_singleton]
  refine ⟨(unit_a.neg).unit, ?_⟩
  simp only [IsUnit.unit_spec]
  unfold etaQ
  linear_combination (2 : OF) * omegaO_sq

theorem Qp_rho : Qp = Ideal.span {3 - omegaO} := by
  rw [Qp_eq, Ideal.span_singleton_eq_span_singleton]
  refine ⟨unit_b.unit, ?_⟩
  simp only [IsUnit.unit_spec]
  linear_combination (2 : OF) * omegaO_sq

theorem two_split : Q * Qp = Ideal.span {2} := by
  rw [Q_eq_span, Qp_eq, Ideal.span_singleton_mul_span_singleton]
  rw [show etaQ * (1 + omegaO) = -2 by unfold etaQ; linear_combination -omegaO_sq,
    Ideal.span_singleton_neg]

theorem Q_ne_Qp : Q ≠ Qp := by
  intro h
  have hs : ((1 : ZMod 2)) ^ 2 - 1 - 4 = 0 := by decide
  let φ := toZMod 2 1 hs
  have hker : Qp ≤ RingHom.ker φ := by
    rw [Qp_eq, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_add,
      map_one]
    have : φ omegaO = 1 := by
      show toZMod 2 1 hs omegaO = 1
      rw [toZMod_apply]
      have hc := coords_eq omegaO 0 1 (by rw [coe_omegaO]; ext <;> simp)
      rw [hc.1, hc.2]; simp
    rw [this]; decide
  have hω : φ omegaO = 1 := by
    show toZMod 2 1 hs omegaO = 1
    rw [toZMod_apply]
    have hc := coords_eq omegaO 0 1 (by rw [coe_omegaO]; ext <;> simp)
    rw [hc.1, hc.2]; simp
  have := hker (h ▸ omegaO_mem_Q)
  rw [RingHom.mem_ker, hω] at this
  exact one_ne_zero this

theorem Q_of (e : OF) (he : algebraMap OF F e = eta) : Q = Ideal.span {e} := by
  have : e = omegaO + 2 := by
    apply NumberField.RingOfIntegers.coe_injective
    rw [he, map_add, map_ofNat]
    show eta = (omegaO : F) + 2
    rw [coe_omegaO, ← omega_eq']; rfl
  rw [this]; exact Q_eta

theorem Qp_of (e : OF) (he : algebraMap OF F e = rho) : Qp = Ideal.span {e} := by
  have : e = 3 - omegaO := by
    apply NumberField.RingOfIntegers.coe_injective
    rw [he, map_sub, map_ofNat]
    show rho = 3 - (omegaO : F)
    rw [coe_omegaO, ← omega_eq']; rfl
  rw [this]; exact Qp_rho

end RamanujanLiftTower136.Tower.DQ136

open RamanujanLiftTower136.Tower in
theorem solution :
    (∀ e : OF, algebraMap OF F e = eta → Q = Ideal.span {e}) ∧
    (∀ e : OF, algebraMap OF F e = rho → Ideal.span {x : OF | algebraMap OF F x = 2 ∨ algebraMap OF F x = omega - 1} = Ideal.span {e}) ∧
    Q * Ideal.span {x : OF | algebraMap OF F x = 2 ∨ algebraMap OF F x = omega - 1} = Ideal.span {2} ∧
    Q ≠ Ideal.span {x : OF | algebraMap OF F x = 2 ∨ algebraMap OF F x = omega - 1} :=
  ⟨RamanujanLiftTower136.Tower.DQ136.Q_of, RamanujanLiftTower136.Tower.DQ136.Qp_of,
    RamanujanLiftTower136.Tower.DQ136.two_split, RamanujanLiftTower136.Tower.DQ136.Q_ne_Qp⟩
