-- Prove2me | solution 1 for SymBoolFunc.projected_annihilator
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:50:53.494279+00:00
-- url     : https://prove2.me/submissions/c6f1e685-43f3-41d9-952d-c0bfa52a7a6c

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Theorems.hex_cc.hex_a3.Thm_SymBoolFunc_norm_mul_sub_circProj_le

section

theorem Multiset.norm_prod_map {α β : Type*} [SeminormedCommRing α] [NormOneClass α] [NormMulClass α] (s : Multiset β) (f : β → α) :
    ‖(s.map f).prod‖ = (s.map (‖f ·‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

end

section

namespace SymBoolFunc

open Filter Polynomial Real MeasureTheory

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem norm_circProj {a : ℂ} (ha : a ≠ 0) : ‖circProj a‖ = 1 := by
  simp [circProj, ha]

theorem multiset_prod_norm_nonneg (s : Multiset ℂ) : 0 ≤ (s.map fun a ↦ ‖a‖).prod :=
  Multiset.prod_nonneg fun x hx ↦ by
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg _

/-- The product form of `norm_mul_sub_circProj_le`. -/
theorem circProj_prod_le (s : Multiset ℂ) (hs : ∀ a ∈ s, a ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) :
    (s.map fun a ↦ ‖a‖).prod * ‖((s.map fun a ↦ X - C (circProj a)).prod).eval z‖ ≤
      Real.exp ((s.map rootDrift).sum) * ‖((s.map fun a ↦ X - C a).prod).eval z‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    have hb : b ≠ 0 := hs b (Multiset.mem_cons_self _ _)
    have ih' := ih (fun a ha ↦ hs a (Multiset.mem_cons_of_mem ha))
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, eval_mul, eval_sub,
      eval_X, eval_C, norm_mul, Real.exp_add]
    have h1 := norm_mul_sub_circProj_le hb hz
    calc _ = (‖b‖ * ‖z - circProj b‖) * ((s.map fun a ↦ ‖a‖).prod *
          ‖((s.map fun a ↦ X - C (circProj a)).prod).eval z‖) := by ring
      _ ≤ _ := mul_le_mul h1 ih' (mul_nonneg (multiset_prod_norm_nonneg s) (norm_nonneg _))
          (by positivity)
      _ = _ := by ring

/-- The projected annihilator `A_∘`: replace each root factor `1 - z/λ_i` of `P ∣ A` by
`1 - z/λ̂_i`. -/
theorem projected_annihilator__sol (Ac Pc : ℂ[X]) (hPc : Pc.Monic) (h0 : Pc.eval 0 ≠ 0)
    (hdvd : Pc ∣ Ac) (hAc : Ac ≠ 0) :
    ∃ Ao : ℂ[X], Ao.natDegree = Ac.natDegree ∧ ‖Ao.eval 0‖ = ‖Ac.eval 0‖ ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖Ao.eval z‖ ≤ Real.exp (totalDrift Pc) * ‖Ac.eval z‖) ∧
      Pc.roots.map circProj ≤ Ao.roots := by
  classical
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ0 : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hQ; exact hAc hQ
  have hroots0 : ∀ a ∈ Pc.roots, a ≠ 0 := by
    intro a ha h; rw [h] at ha; exact h0 ((mem_roots hPc.ne_zero).mp ha)
  have hPprod : Pc = (Pc.roots.map fun a ↦ X - C a).prod := by
    have := (IsAlgClosed.splits Pc).eq_prod_roots
    rwa [hPc.leadingCoeff, C_1, one_mul] at this
  set c : ℂ := (((Pc.roots.map fun a ↦ ‖a‖).prod : ℝ) : ℂ) with hc
  have hcpos : 0 < (Pc.roots.map fun a ↦ ‖a‖).prod := Multiset.prod_pos fun x hx ↦ by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx; exact norm_pos_iff.mpr (hroots0 a ha)
  have hc0 : c ≠ 0 := by rw [hc]; exact_mod_cast hcpos.ne'
  set Pp := (Pc.roots.map fun a ↦ X - C (circProj a)).prod with hPp
  have hPpm : Pp.Monic := monic_multiset_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C _
  have hPproots : Pp.roots = Pc.roots.map circProj := by
    have : (Pc.roots.map fun a ↦ X - C (circProj a)) =
        ((Pc.roots.map circProj).map fun a ↦ X - C a) := by rw [Multiset.map_map]; rfl
    rw [hPp, this, roots_multiset_prod_X_sub_C]
  have hPpdeg : Pp.natDegree = Pc.natDegree := by
    rw [← IsAlgClosed.card_roots_eq_natDegree, hPproots, Multiset.card_map,
      IsAlgClosed.card_roots_eq_natDegree]
  refine ⟨C c * Pp * Q, ?_, ?_, ?_, ?_⟩
  · rw [hQ, natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc0) hPpm.ne_zero) hQ0,
      natDegree_C_mul hc0, natDegree_mul hPc.ne_zero hQ0, hPpdeg]
  · have hPp0 : ‖Pp.eval 0‖ = 1 := by
      rw [hPp, eval_multiset_prod, Multiset.map_map, Multiset.norm_prod_map]
      apply Multiset.prod_eq_one
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
      simp [norm_circProj (hroots0 a ha)]
    have hPc0 : ‖Pc.eval 0‖ = (Pc.roots.map fun a ↦ ‖a‖).prod := by
      conv_lhs => rw [hPprod]
      rw [eval_multiset_prod, Multiset.map_map, Multiset.norm_prod_map]
      congr 1; apply Multiset.map_congr rfl; intro a _; simp
    rw [hQ, eval_mul, eval_mul, eval_mul, eval_C, norm_mul, norm_mul, norm_mul, hPp0, hPc0, hc,
      Complex.norm_real, Real.norm_of_nonneg hcpos.le, mul_one]
  · intro z hz
    rw [hQ, eval_mul, eval_mul, eval_mul, eval_C, norm_mul, norm_mul, norm_mul, hc,
      Complex.norm_real, Real.norm_of_nonneg hcpos.le]
    have := circProj_prod_le Pc.roots hroots0 hz
    rw [← hPprod] at this
    calc _ = ((Pc.roots.map fun a ↦ ‖a‖).prod * ‖Pp.eval z‖) * ‖Q.eval z‖ := by ring
      _ ≤ (Real.exp (totalDrift Pc) * ‖Pc.eval z‖) * ‖Q.eval z‖ := by
          exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = _ := by ring
  · rw [← hPproots]
    exact roots.le_of_dvd (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc0) hPpm.ne_zero) hQ0)
      ⟨C c * Q, by ring⟩

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.projected_annihilator__sol := @SymBoolFunc.projected_annihilator__sol
