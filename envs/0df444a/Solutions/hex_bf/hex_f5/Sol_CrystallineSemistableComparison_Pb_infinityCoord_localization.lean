-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.infinityCoord_localization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:36:20.484737+00:00
-- url     : https://prove2.me/submissions/221b8990-a1e1-46c3-8a6e-49e409946faf

import Mathlib
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
import Definitions.hex_c1.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_InfinityCoordAlgebraicIndependent
import Theorems.hex_a8.hex_1e.Thm_P2M_CrystallineSemistableComparison_Pb_tpow_add__9b4161b6b3bf
import Theorems.hex_89.hex_8e.Thm_CrystallineSemistableComparison_Pb_torusS_le_span
import Theorems.hex_0f.hex_8f.Thm_CrystallineSemistableComparison_Pb_infinityCoord_inv_mem
import Theorems.hex_7a.hex_59.Thm_CrystallineSemistableComparison_Pb_infinityCoord_algebraicIndependent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution (t : Fin (n + 1) → Rˣ) (ht : AlgebraicIndependent K fun k => (t k : R)) :
    Function.Injective (MvPolynomial.aeval (fun k => (⟨u0 t k, infinityCoord_mem_torus t k⟩ : torusS K t (Finset.univ.erase 0))) :
      MvPolynomial (Fin (n + 1)) K →ₐ[K] torusS K t (Finset.univ.erase 0)) ∧
    ∀ a : torusS K t (Finset.univ.erase 0), ∃ f g : MvPolynomial (Fin (n + 1)) K,
      IsUnit (MvPolynomial.aeval (fun k => (⟨u0 t k, infinityCoord_mem_torus t k⟩ : torusS K t (Finset.univ.erase 0))) g) ∧
      a * MvPolynomial.aeval (fun k => (⟨u0 t k, infinityCoord_mem_torus t k⟩ : torusS K t (Finset.univ.erase 0))) g =
        MvPolynomial.aeval (fun k => (⟨u0 t k, infinityCoord_mem_torus t k⟩ : torusS K t (Finset.univ.erase 0))) f := by
  classical
  have hval : ∀ p : MvPolynomial (Fin (n + 1)) K,
      ((MvPolynomial.aeval (fun k => (⟨u0 t k, infinityCoord_mem_torus t k⟩ : torusS K t (Finset.univ.erase 0))) p :
        torusS K t (Finset.univ.erase 0)) : R) = MvPolynomial.aeval (fun k => (u0 t k : R)) p := fun p =>
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun k => (⟨u0 t k, infinityCoord_mem_torus t k⟩ : torusS K t (Finset.univ.erase 0)))
      (torusS K t (Finset.univ.erase 0)).val) p
  refine ⟨fun p q hpq => infinityCoord_algebraicIndependent t ht (by rw [← hval, ← hval, hpq]), ?_⟩
  have key : ∀ x ∈ Submodule.span K (tpow t '' expS (Finset.univ.erase (0 : Fin (n + 2)))),
      ∃ (f : MvPolynomial (Fin (n + 1)) K) (e : Fin n → ℕ),
        x * ∏ j, (u0 t j.succ : R) ^ e j = MvPolynomial.aeval (fun k => (u0 t k : R)) f := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      have hm' := (mem_exponentSet_zero_iff m).1 hm
      refine ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
          (Fin.cons (Int.toNat (-∑ k, m k)) fun j => Int.toNat (m j.succ) : Fin (n + 1) → ℕ)) 1,
        fun j => Int.toNat (-m j.succ), ?_⟩
      rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      have e1 : ∏ j : Fin n, (u0 t j.succ : R) ^ Int.toNat (-m j.succ) =
          (((∏ i, u0 t i ^ (Fin.cons 0 (fun j => Int.toNat (-m j.succ)) : Fin (n + 1) → ℕ) i : Rˣ)) : R) := by
        rw [Fin.prod_univ_succ]; simp
      have e2 : ∏ i, (u0 t i : R) ^ (Finsupp.equivFunOnFinite.symm
          (Fin.cons (Int.toNat (-∑ k, m k)) fun j => Int.toNat (m j.succ) : Fin (n + 1) → ℕ)) i =
          (((∏ i, u0 t i ^ (Fin.cons (Int.toNat (-∑ k, m k)) fun j => Int.toNat (m j.succ) : Fin (n + 1) → ℕ) i : Rˣ))
            : R) := by
        simp
      rw [e1, e2, infinityCoord_prod_pow, infinityCoord_prod_pow, ← tpow_add']
      congr 1
      have h1 : ∑ j : Fin n, ((Int.toNat (m j.succ) : ℕ) : ℤ) - ∑ j : Fin n, ((Int.toNat (-m j.succ) : ℕ) : ℤ) =
          ∑ j : Fin n, m j.succ := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => Int.toNat_sub_toNat_neg _
      have h2 : ∑ k, m k = m 0 + ∑ j : Fin n, m j.succ := Fin.sum_univ_succ _
      have h4 : ((Int.toNat (-∑ k, m k) : ℕ) : ℤ) = -∑ k, m k := Int.toNat_of_nonneg (by linarith)
      funext i
      induction i using Fin.cases with
      | zero =>
        rw [h2] at h4
        simp only [infinityExponent, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.add_apply]
        push_cast
        linarith
      | succ j =>
        simp only [infinityExponent, Fin.cons_succ, Pi.add_apply]
        omega
    | zero => exact ⟨0, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨f1, e1, h1⟩ := hx
      obtain ⟨f2, e2, h2⟩ := hy
      refine ⟨f1 * ∏ j : Fin n, MvPolynomial.X j.succ ^ e2 j + f2 * ∏ j : Fin n, MvPolynomial.X j.succ ^ e1 j,
        e1 + e2, ?_⟩
      simp only [map_add, map_mul, map_prod, map_pow, MvPolynomial.aeval_X, Pi.add_apply, pow_add,
        Finset.prod_mul_distrib]
      rw [← h1, ← h2]; ring
    | smul c x _ hx =>
      obtain ⟨f, e, h⟩ := hx
      exact ⟨c • f, e, by rw [map_smul, ← h, smul_mul_assoc]⟩
  intro a
  obtain ⟨f, e, h⟩ := key a.1 (torusS_le_span t _ a.2)
  refine ⟨f, ∏ j : Fin n, MvPolynomial.X j.succ ^ e j, ?_, ?_⟩
  · rw [map_prod]
    refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one (fun j _ => ?_)
    rw [map_pow, MvPolynomial.aeval_X]
    refine IsUnit.pow _ (IsUnit.of_mul_eq_one ⟨_, infinityCoord_inv_mem t j⟩ (Subtype.ext ?_))
    simp
  · apply Subtype.ext
    rw [Subalgebra.coe_mul, hval, hval, ← h]
    simp [map_prod]
end CrystallineSemistableComparison.Pb
